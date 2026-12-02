// Exact rational arithmetic shared by the interpreter, the VM and the native runtime.
//
// This file is deliberately self-contained (no `use crate::...`, no inner `//!` docs) because
// it is also pasted verbatim into the standalone programs emitted by `codegen`.
//
// A `Rat` is always normalized: `den > 0`, `gcd(|num|, den) == 1`, and zero is `0/1`.
// Structural equality and hashing are therefore sound. Every operation is checked: overflow of
// the i128 numerator/denominator and division by zero return an `Err` with a fixed message.

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Rat {
    pub num: i128,
    pub den: i128,
}

fn rat_gcd(a: u128, b: u128) -> u128 {
    let (mut a, mut b) = (a, b);
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a
}

impl Rat {
    pub const ZERO: Rat = Rat { num: 0, den: 1 };

    pub fn from_i64(n: i64) -> Rat {
        Rat {
            num: n as i128,
            den: 1,
        }
    }

    /// Builds the normalized `n/d`; `d == 0` is an error.
    pub fn new(n: i128, d: i128) -> Result<Rat, String> {
        if d == 0 {
            return Err(format!("Rational division by zero: {}/0", n));
        }
        let g = rat_gcd(n.unsigned_abs(), d.unsigned_abs());
        // g >= 1 because d != 0; it fits i128 unless both are i128::MIN (g = 2^127).
        let g = i128::try_from(g)
            .map_err(|_| format!("Rational overflow: normalizing {}/{}", n, d))?;
        let (mut n, mut d) = (n / g, d / g);
        if d < 0 {
            n = n
                .checked_neg()
                .ok_or_else(|| format!("Rational overflow: normalizing {}/{}", n, d))?;
            d = d
                .checked_neg()
                .ok_or_else(|| format!("Rational overflow: normalizing {}/{}", n, d))?;
        }
        Ok(Rat { num: n, den: d })
    }

    pub fn checked_add(self, o: Rat) -> Result<Rat, String> {
        let err = || format!("Rational addition overflow: {} + {}", self, o);
        let g = rat_gcd(self.den as u128, o.den as u128) as i128;
        let l = self.den / g;
        let r = o.den / g;
        let n = self
            .num
            .checked_mul(r)
            .and_then(|a| o.num.checked_mul(l).and_then(|b| a.checked_add(b)))
            .ok_or_else(err)?;
        let d = self.den.checked_mul(r).ok_or_else(err)?;
        Rat::new(n, d).map_err(|_| err())
    }

    pub fn checked_sub(self, o: Rat) -> Result<Rat, String> {
        let neg = o.num.checked_neg().ok_or_else(|| {
            format!("Rational subtraction overflow: {} - {}", self, o)
        })?;
        self.checked_add(Rat { num: neg, den: o.den }).map_err(|_| {
            format!("Rational subtraction overflow: {} - {}", self, o)
        })
    }

    pub fn checked_mul(self, o: Rat) -> Result<Rat, String> {
        let err = || format!("Rational multiplication overflow: {} * {}", self, o);
        // Cross-reduce first so that intermediate products stay as small as possible.
        let g1 = rat_gcd(self.num.unsigned_abs(), o.den as u128).max(1) as i128;
        let g2 = rat_gcd(o.num.unsigned_abs(), self.den as u128).max(1) as i128;
        let n = (self.num / g1).checked_mul(o.num / g2).ok_or_else(err)?;
        let d = (self.den / g2).checked_mul(o.den / g1).ok_or_else(err)?;
        Rat::new(n, d).map_err(|_| err())
    }

    pub fn checked_div(self, o: Rat) -> Result<Rat, String> {
        if o.num == 0 {
            return Err(format!("Rational division by zero: {} / {}", self, o));
        }
        let inv = Rat::new(o.den, o.num)
            .map_err(|_| format!("Rational division overflow: {} / {}", self, o))?;
        self.checked_mul(inv)
            .map_err(|_| format!("Rational division overflow: {} / {}", self, o))
    }

    pub fn checked_neg(self) -> Result<Rat, String> {
        let n = self
            .num
            .checked_neg()
            .ok_or_else(|| format!("Rational negation overflow: -{}", self))?;
        Ok(Rat { num: n, den: self.den })
    }

    pub fn checked_abs(self) -> Result<Rat, String> {
        if self.num < 0 {
            self.checked_neg()
                .map_err(|_| format!("Rational abs overflow: abs({})", self))
        } else {
            Ok(self)
        }
    }

    /// Exact three-way comparison that cannot overflow (continued-fraction walk).
    pub fn compare(self, o: Rat) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        let (mut a, mut b, mut c, mut d) = (self.num, self.den, o.num, o.den);
        loop {
            let (q1, q2) = (a.div_euclid(b), c.div_euclid(d));
            let (r1, r2) = (a.rem_euclid(b), c.rem_euclid(d));
            let ord = if q1 != q2 {
                q1.cmp(&q2)
            } else {
                match (r1 == 0, r2 == 0) {
                    (true, true) => Ordering::Equal,
                    (true, false) => Ordering::Less,
                    (false, true) => Ordering::Greater,
                    (false, false) => {
                        // r1/b ? r2/d  <=>  d/r2 ? b/r1 (two reversals cancel)
                        (a, b, c, d) = (d, r2, b, r1);
                        continue;
                    }
                }
            };
            return ord;
        }
    }

    pub fn num_i64(self) -> Result<i64, String> {
        i64::try_from(self.num)
            .map_err(|_| format!("num: numerator {} does not fit in Int (i64)", self.num))
    }

    pub fn den_i64(self) -> Result<i64, String> {
        i64::try_from(self.den)
            .map_err(|_| format!("den: denominator {} does not fit in Int (i64)", self.den))
    }
}

impl std::fmt::Display for Rat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}/{}", self.num, self.den)
    }
}
