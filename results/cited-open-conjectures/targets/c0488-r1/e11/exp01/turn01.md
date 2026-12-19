```python
from pathlib import Path
from math import comb
from itertools import product

print("Local inputs:", sorted(p.name for p in Path.cwd().iterdir())[:100])

def mac(h, i):
    ans = 0
    while h and i:
        n = i
        while comb(n + 1, i) <= h:
            n += 1
        h -= comb(n, i)
        ans += comb(n + 1, i + 1)
        i -= 1
    return ans

def strict_growth(h, i):
    return mac(h, i) - int(h > 0)

def ci(v):
    return tuple(sum(sum(e) == j for e in product(range(3), repeat=v))
                 for j in range(2*v + 1))

U, V = ci(5), ci(4)
print("Five- and four-cubic CI rows:", U, V)
print("If all five restrictions are independent, h(A/l)_4 =",
      V[4]-4, "+ dim Ann_B(g)_1;",
      "h(A)_4-h(A)_3 =", U[4]-U[3])
print("Socle degrees: B/Ann(g) =", 8-3, "; binary cubic CI =", 2*(3-1))
print("Rank<=5 codimension in 7x7 matrices:", (7-5)**2)
print("Product locus dimension lower bound, then projective fiber lower bound:", 11-4, 11-4-4)

# Use J=(T) before passing to the possibly larger point ideal I.
# Write D=R/(J:l), C=R/(J,l); h(R/J)_4 = D_3+C_4.
print("s   D2  C3  max_D3  max_C4  min_dim_R1T  min_dim_A1E")
for s in range(4, 9):
    d2 = 15-s
    c3 = 20-(12-s)
    d3 = strict_growth(d2, 2)
    c4 = min(V[4], strict_growth(c3, 3))
    shadow = comb(8,4)-d3-c4
    print(s, d2, c3, d3, c4, shadow, shadow-25)
```

