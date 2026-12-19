REPORT:

**No primitive-predecessor counterexample exists at \(n=38,40,41\).** At all three lengths, every primitive predecessor and its true successor differed in exactly one bit **as first-occurrence words**, without rotation.

| \(n\) | Nonconstant necklaces | Successor pairs with primitive predecessor | One-bit failures among those pairs | One-bit failures with periodic predecessor |
|---:|---:|---:|---:|---:|
| 38 | 7,233,642,928 | 7,233,615,333 | 0 | 13,797 |
| 40 | 27,487,816,990 | 27,487,764,474 | 0 | 26,286 |
| 41 | 53,634,713,550 | 53,634,713,549 | 0 | 0 |

The unrestricted SAT runs **timed out** at 55 seconds each; only the restrictions where \(x\) starts with \(0^{\lfloor n/2\rfloor}\) returned UNSAT. The definitive result came from a separate exhaustive computation: it grouped canonical ranks by prefix, checked tied rotations by full rank comparison, and checked one-bit steps both within groups and across their boundaries. The necklace totals matched independent Burnside counts. Since the true successor is a one-flip neighbor of every primitive predecessor having a successor, no proposed interval \((r,t]\) can exclude all one-flip neighbors.

The periodic SAT control at \(n=9\) gave `001001001` → `011011011`, with canonical ranks \(113,146\), \(H(114)=H(146)=10\), and minimum rotation distance \(3\). Its predecessor is `(001)` repeated three times, so it is not a candidate. The primitive-witness hypothesis is ruled out at the three requested lengths; the unrestricted conjecture remains open.
