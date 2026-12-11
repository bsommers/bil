//! Exact rational arithmetic over `i128` with checked operations (shared by `bil-smt` and the
//! `z3` proof checker). Every operation returns `None` on overflow so callers fail closed.

use std::cmp::Ordering;
use std::fmt;

/// A normalized rational `n / d` with `d > 0` and `gcd(|n|, d) == 1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rat {
    n: i128,
    d: i128,
}

fn gcd(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Rat {
    pub const ZERO: Rat = Rat { n: 0, d: 1 };
    pub const ONE: Rat = Rat { n: 1, d: 1 };

    pub fn from_int(n: i128) -> Rat {
        Rat { n, d: 1 }
    }

    /// Builds `n / d`, normalizing sign and common factors. `None` when `d == 0` or on overflow.
    pub fn new(n: i128, d: i128) -> Option<Rat> {
        if d == 0 {
            return None;
        }
        let g = i128::try_from(gcd(n.unsigned_abs(), d.unsigned_abs())).ok()?;
        let (mut n, mut d) = (n / g, d / g);
        if d < 0 {
            n = n.checked_neg()?;
            d = d.checked_neg()?;
        }
        Some(Rat { n, d })
    }

    pub fn numer(&self) -> i128 {
        self.n
    }

    pub fn denom(&self) -> i128 {
        self.d
    }

    pub fn is_zero(&self) -> bool {
        self.n == 0
    }

    pub fn is_int(&self) -> bool {
        self.d == 1
    }

    pub fn signum(&self) -> i32 {
        self.n.signum() as i32
    }

    pub fn neg(&self) -> Option<Rat> {
        Some(Rat {
            n: self.n.checked_neg()?,
            d: self.d,
        })
    }

    pub fn abs(&self) -> Option<Rat> {
        if self.n < 0 {
            self.neg()
        } else {
            Some(*self)
        }
    }

    pub fn add(&self, o: &Rat) -> Option<Rat> {
        let g = i128::try_from(gcd(self.d as u128, o.d as u128)).ok()?;
        let l = (self.d / g).checked_mul(o.d)?;
        let a = self.n.checked_mul(o.d / g)?;
        let b = o.n.checked_mul(self.d / g)?;
        Rat::new(a.checked_add(b)?, l)
    }

    pub fn sub(&self, o: &Rat) -> Option<Rat> {
        self.add(&o.neg()?)
    }

    pub fn mul(&self, o: &Rat) -> Option<Rat> {
        // Cross-reduce first to keep intermediates small.
        let g1 = i128::try_from(gcd(self.n.unsigned_abs(), o.d as u128)).ok()?.max(1);
        let g2 = i128::try_from(gcd(o.n.unsigned_abs(), self.d as u128)).ok()?.max(1);
        let n = (self.n / g1).checked_mul(o.n / g2)?;
        let d = (self.d / g2).checked_mul(o.d / g1)?;
        Rat::new(n, d)
    }

    pub fn div(&self, o: &Rat) -> Option<Rat> {
        if o.n == 0 {
            return None;
        }
        self.mul(&Rat::new(o.d, o.n)?)
    }

    /// Greatest integer `<= self`.
    pub fn floor(&self) -> i128 {
        self.n.div_euclid(self.d)
    }

    /// Least integer `>= self`.
    pub fn ceil(&self) -> Option<i128> {
        let f = self.floor();
        if self.d == 1 {
            Some(f)
        } else {
            f.checked_add(1)
        }
    }

    /// Exact comparison; `None` only if the cross products overflow.
    pub fn checked_cmp(&self, o: &Rat) -> Option<Ordering> {
        Some(self.n.checked_mul(o.d)?.cmp(&o.n.checked_mul(self.d)?))
    }

    /// Parses an SMT-LIB numeral or decimal (`3`, `-2`, `0.5`, `12.0`). `None` on bad syntax or
    /// overflow.
    pub fn parse_decimal(s: &str) -> Option<Rat> {
        let (neg, body) = match s.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, s),
        };
        let (int_part, frac_part) = match body.split_once('.') {
            Some((i, f)) => (i, f),
            None => (body, ""),
        };
        if int_part.is_empty()
            || !int_part.bytes().all(|b| b.is_ascii_digit())
            || !frac_part.bytes().all(|b| b.is_ascii_digit())
            || (body.contains('.') && frac_part.is_empty())
        {
            return None;
        }
        let mut n: i128 = int_part.parse().ok()?;
        let mut d: i128 = 1;
        for b in frac_part.bytes() {
            n = n.checked_mul(10)?.checked_add(i128::from(b - b'0'))?;
            d = d.checked_mul(10)?;
        }
        if neg {
            n = n.checked_neg()?;
        }
        Rat::new(n, d)
    }

    /// True when `s` has the lexical shape of a decimal literal (`digits '.' digits`).
    pub fn is_decimal_literal(s: &str) -> bool {
        match s.split_once('.') {
            Some((i, f)) => {
                !i.is_empty()
                    && !f.is_empty()
                    && i.bytes().all(|b| b.is_ascii_digit())
                    && f.bytes().all(|b| b.is_ascii_digit())
            }
            None => false,
        }
    }

    /// Renders as an SMT-LIB `Real` value in the same shape `z3` prints: `1.0`, `(- 1.0)`,
    /// `(/ 1.0 2.0)`, `(- (/ 1.0 2.0))`.
    pub fn to_smt(&self) -> String {
        let mag = |n: u128, d: i128| {
            if d == 1 {
                format!("{}.0", n)
            } else {
                format!("(/ {}.0 {}.0)", n, d)
            }
        };
        let body = mag(self.n.unsigned_abs(), self.d);
        if self.n < 0 {
            format!("(- {})", body)
        } else {
            body
        }
    }
}

impl PartialOrd for Rat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Rat {
    /// Total order; uses a continued-fraction comparison when cross products overflow, so it
    /// never panics and never guesses.
    fn cmp(&self, o: &Self) -> Ordering {
        if let Some(ord) = self.checked_cmp(o) {
            return ord;
        }
        let first = self.floor().cmp(&o.floor());
        if first != Ordering::Equal {
            return first;
        }
        // Equal integer parts: compare fractional parts ra/da vs rb/db in [0, 1).
        let (mut ra, mut da) = (self.n.rem_euclid(self.d), self.d);
        let (mut rb, mut db) = (o.n.rem_euclid(o.d), o.d);
        let mut flipped = false;
        loop {
            let ord = match (ra == 0, rb == 0) {
                (true, true) => Ordering::Equal,
                (true, false) => Ordering::Less,
                (false, true) => Ordering::Greater,
                (false, false) => {
                    // ra/da < rb/db  <=>  db/rb < da/ra
                    let (qa, qb) = (da / ra, db / rb);
                    if qa != qb {
                        // reciprocal comparison reverses the order
                        qb.cmp(&qa)
                    } else {
                        let (nra, nrb) = (da % ra, db % rb);
                        da = ra;
                        db = rb;
                        ra = nra;
                        rb = nrb;
                        flipped = !flipped;
                        continue;
                    }
                }
            };
            return if flipped { ord.reverse() } else { ord };
        }
    }
}

impl fmt::Display for Rat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.d == 1 {
            write!(f, "{}", self.n)
        } else {
            write!(f, "{}/{}", self.n, self.d)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalizes_and_computes_exactly() {
        let half = Rat::new(2, 4).unwrap();
        assert_eq!((half.numer(), half.denom()), (1, 2));
        let third = Rat::new(1, -3).unwrap();
        assert_eq!((third.numer(), third.denom()), (-1, 3));
        assert_eq!(half.add(&third).unwrap(), Rat::new(1, 6).unwrap());
        assert_eq!(half.mul(&third).unwrap(), Rat::new(-1, 6).unwrap());
        assert_eq!(half.div(&third).unwrap(), Rat::new(-3, 2).unwrap());
        assert!(half.div(&Rat::ZERO).is_none());
        assert_eq!(Rat::new(-7, 2).unwrap().floor(), -4);
        assert_eq!(Rat::new(-7, 2).unwrap().ceil(), Some(-3));
    }

    #[test]
    fn parses_and_prints_smt_values() {
        assert_eq!(Rat::parse_decimal("0.25").unwrap(), Rat::new(1, 4).unwrap());
        assert_eq!(Rat::parse_decimal("-3").unwrap(), Rat::from_int(-3));
        assert!(Rat::parse_decimal("1.").is_none());
        assert!(Rat::parse_decimal("a").is_none());
        assert_eq!(Rat::new(1, 2).unwrap().to_smt(), "(/ 1.0 2.0)");
        assert_eq!(Rat::new(-3, 2).unwrap().to_smt(), "(- (/ 3.0 2.0))");
        assert_eq!(Rat::from_int(-1).to_smt(), "(- 1.0)");
        assert_eq!(Rat::from_int(0).to_smt(), "0.0");
    }

    #[test]
    fn overflow_yields_none() {
        let big = Rat::from_int(i128::MAX);
        assert!(big.add(&big).is_none());
        assert!(big.mul(&big).is_none());
        assert!(Rat::parse_decimal("99999999999999999999999999999999999999999").is_none());
    }

    #[test]
    fn ordering_is_total_even_when_cross_products_overflow() {
        let a = Rat::new(i128::MAX, i128::MAX - 1).unwrap();
        let b = Rat::new(i128::MAX - 2, i128::MAX - 3).unwrap();
        assert!(a.checked_cmp(&b).is_none());
        // a = 1 + 1/(M-1), b = 1 + 1/(M-3): b > a
        assert_eq!(a.cmp(&b), Ordering::Less);
        assert_eq!(b.cmp(&a), Ordering::Greater);
    }
}
