```python
from collections import Counter
from fractions import Fraction as F

# Uniform certificate for every admissible m >= 12.
# l=m-1 is odd, s <= (l-1)/2 after exchanging P,Q, and t=l-s >= 6.
pair = [(1 << ((j+1) % 5)) | (1 << ((j+2) % 5)) for j in range(5)]

def has_translate(rows):
    return any(rows[a] & pair[j] == pair[j]
               and all(r == a or x & (1 << j) for r,x in enumerate(rows))
               for a in range(len(rows)) for j in range(5))

def power2(k):
    return F(2)**k

def certify(nonconstant):
    counts, maxima, unresolved = Counter(), {}, []
    for Q in range(32):
        for P in (range(32) if nonconstant else [Q]):
            if nonconstant and P == Q:
                continue
            X = P & Q
            for E in range(32):
                # Disjoint P-row sets give 2s copies of X and l-2s >= 1
                # copies of Q. A witness survives reducing to two X and one
                # Q, since identical exceptional rows are interchangeable.
                rows = (E,X,X,Q) if nonconstant else (E,Q,Q)
                if not has_translate(rows):
                    counts["fail overlap"] += 1
                    continue
                assert X and E
                if X & 1 and E & 6 == 6:
                    counts["already in star"] += 1
                    continue

                # Relative to the fixed star, any j != 0 translate costs
                # at least m-2 free bits. 4m/2^(m-2) decreases for m>=12.
                kept = F(4*12, 2**10)
                if X & 1:
                    # All seeds lack part of the row-0 pair. A column-0
                    # witness must use row 0 as an ordinary row.
                    kept += F(1,2) if E & 1 else 0
                else:
                    # A specific nonzero row lacking column 0 must be the
                    # exception: its pair and row 0's bit 0 all cost bits.
                    kept += F(1,8) if E & 1 else 0

                # Bound ALL seed supersets (hence also those outside star).
                # Every ordinary row contains X; >=t contain Q. Conditional
                # on X, the number containing Q is Bin(l, 2^(-|Q\X|)).
                d = (Q & ~X).bit_count()
                if d == 0:
                    majority = F(1)
                elif d == 1:
                    majority = F(1,2)
                else:
                    # Markov on 3^Y at Y >= (l+1)/2:
                    # (3/2)^l / 3^((l+1)/2) <= (1/2)(3/4)^5.
                    majority = F(1,2)*F(3,4)**5
                gained = power2(2-E.bit_count()-11*(X.bit_count()-1))*majority
                bound = kept + gained
                if bound < 1:
                    label = "strict by counting bound"
                    counts[label] += 1
                    if label not in maxima or bound > maxima[label][0]:
                        maxima[label] = (bound,E,P,Q)
                elif Q == X and X.bit_count() == 1 and E == pair[X.bit_length()-1]:
                    # >=2 identical singleton Q rows force the column;
                    # E lacks that column, so row 0 is the only exception.
                    # Every seed has that same unique translate, and every
                    # retained word must contain it.
                    counts["contained in another translate-star"] += 1
                else:
                    unresolved.append((E,P,Q,kept,gained))
    print("nonconstant:",nonconstant,"counts:",dict(counts),
          "max strict (fraction,E,P,Q):",maxima,
          "unresolved:",len(unresolved),unresolved[:5],flush=True)

for nonconstant in (False,True):
    certify(nonconstant)
```
