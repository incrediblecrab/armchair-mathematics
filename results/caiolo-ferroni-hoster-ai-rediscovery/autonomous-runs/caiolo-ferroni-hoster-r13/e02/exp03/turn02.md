```python
from itertools import product, groupby
from math import comb
from fractions import Fraction

# Compute G for the same presentation with u,v,w left symbolic, in the
# basis binom(u,i)*binom(v,j)*binom(w,k). Look for common root separators.
N = (1, 2, 4, 3, 6, 5)  # A, B, C, AB, BC, CA
capacity = tuple(sum(c for bit,c in zip((1,2,4),(2,3,4)) if J & bit)
                 for J in range(8))
inside = [tuple((n & J) == n for n in N) for J in range(8)]
zero = (0,0,0)

def flat_templates():
    out = []
    for J in range(8):
        # J is the largest minimizing slot set in the Hall rank formula.
        # All classes inside J are full. In particular J contains >capacity
        # many pure elements per block, so no minimizer can omit such a block.
        # Strict inequalities for supersets make J the unique minimizer.
        domains = [[0] if full else range(capacity[n])
                   for n,full in zip(N,inside[J])]
        supers = [(capacity[K]-capacity[J],
                   [i for i in range(6) if inside[K][i] and not inside[J][i]])
                  for K in range(8) if K != J and (K & J) == J]
        for t in product(*domains):
            if all(sum(t[i] for i in ix) < gap for gap,ix in supers):
                out.append((capacity[J]+sum(t), J, t))
    return sorted(out)

def symbolic_gamma():
    done = []
    for r,J,t in flat_templates():
        if not r:
            done.append((0,J,t,{zero:[1]}))
            continue
        sums = {}
        for k,K,s,fs in done:
            if k >= r or K & ~J:
                continue
            q = 1
            shift = [0,0,0]
            for i in range(6):
                if not inside[J][i]:
                    if s[i] > t[i]:
                        q = 0
                        break
                    q *= comb(t[i],s[i])
                elif not inside[K][i]:
                    if i < 3:
                        q *= comb((3,4,5)[i],s[i])
                    else:
                        shift[i-3] = s[i]
            if not q:
                continue
            for e,p in fs.items():
                # F_s only uses variables already saturated at K. Each new
                # binomial factor is therefore in a previously unused variable.
                assert not any(a and b for a,b in zip(e,shift))
                v = tuple(a+b for a,b in zip(e,shift))
                key = (k,v)
                if key not in sums:
                    sums[key] = [0]*(k+1)
                row = sums[key]
                for h,c in enumerate(p):
                    row[h] += q*c

        F = {}
        for (k,e),row in sums.items():
            p = F.setdefault(e,[0]*(r+1))
            sign = (-1)**(r-k+1)
            for h,c in enumerate(row):
                for j in range(h,h+r-k+1):
                    p[j] += sign*c
        assert all(p == p[::-1] for p in F.values())
        if J == 7:
            assert r == 9
            H = {e:p[:] for e,p in F.items()}
            for (k,e),row in sums.items():
                for h,c in enumerate(row):
                    H[e][9-k+h] += (-1)**(9-k)*c
            ans = {}
            for e,p in H.items():
                assert not p[9] and p[:9] == p[:9][::-1]
                g = []
                for j in range(5):
                    g.append(p[j]-sum(g[i]*comb(8-2*i,j-i) for i in range(j)))
                if any(g):
                    ans[e] = tuple(g)
            return ans
        done.append((r,J,t,F))
    raise AssertionError("top missing")

W = symbolic_gamma()

def evaluate(mixed):
    g = [0]*5
    for (i,j,k),p in W.items():
        w = comb(mixed[0],i)*comb(mixed[1],j)*comb(mixed[2],k)
        for h,c in enumerate(p):
            g[h] += w*c
    return tuple(g)

assert evaluate((0,0,0)) == (24,7060,127723,313517,62640)
assert evaluate((2,2,4)) == (42240,12135200,200340792,447617867,81712057)
assert evaluate((64,4096,2)) == (16021410315522961785698,3960230952653762689858260,
    60496863316509898734189306,127675605780659742114061129,22244139644933357131842561)
print("symbolic weights:",len(W),"max total binomial degree:",max(map(sum,W)),
      "min coefficients by gamma degree:",[min(g[i] for g in W.values()) for i in range(5)])

def scaled(g,t):
    a,b = t.numerator,t.denominator
    return sum(c*a**i*b**(4-i) for i,c in enumerate(g))

grid = sorted({-Fraction(a,b) for a in range(1,41) for b in range(1,129)})
def common(t):
    base = scaled(W[zero],t)
    sg = (base>0)-(base<0)
    return sg if sg and all(sg*scaled(g,t)>=0 for g in W.values()) else 0

for sg,pts in groupby(grid,key=common):
    pts = list(pts)
    if sg:
        t = min(pts,key=lambda v:abs(v.numerator)+v.denominator)
        values = [sg*scaled(g,t) for g in W.values()]
        print("common sign",sg,"at",t,"min signed integer coefficient",min(values),
              "constant-basis coefficient",sg*scaled(W[zero],t),"zeros",values.count(0))
for t in map(Fraction,("-1","-1/3","-1/15","-1/30")):
    sg = 1 if t == -Fraction(1,3) else -1
    bad = [e for e,g in W.items() if sg*scaled(g,t)<0]
    print("diagnostic",t,"wrong signs",len(bad),"examples",bad[:8])
```
