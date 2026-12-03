```python
from collections import Counter
from functools import cache
from math import comb

def search(p, m):
    r = m*p + 1
    D = r*(p-1) + 1
    h = 2*p - 2
    mask = (1 << (D+1)) - 1
    weights = range(2, p-1)
    assert D % p == 0

    @cache
    def lengths(A, B, residue):
        return tuple(sorted({a+b for a in range(A+1) for b in range(B+1)
                             if (a-b) % p == residue}))

    @cache
    def folded(A, B, residue, size, reverse):
        ls = lengths(A, B, residue)
        z = (1 << D) if reverse else 1
        for _ in range(size):
            nxt = 0
            for j in ls:
                nxt |= (z >> j) if reverse else (z << j)
            z = nxt & mask
            if not z:
                break
        return z

    @cache
    def diagonal(C, E):
        # Ordered by |t| so the first successful net is diagnostic.
        return tuple(sorted(((c-e, c+e) for c in range(C+1)
                             for e in range(E+1) if c != e),
                            key=lambda x: (abs(x[0]), x[1], x[0])))

    def verify(s, w, A, B, F, H, C, E):
        # Independent indexed count, using integer coefficients, not bitsets.
        counts = {}
        for t in range(-E, C+1):
            poly = [1] + [0]*D
            for size, weight, P, Q in ((s, 1, A, B), (r-s, w, F, H)):
                coeff = Counter()
                for a in range(P+1):
                    for b in range(Q+1):
                        if (a-b+weight*t) % p == 0:
                            coeff[a+b] += comb(P,a)*comb(Q,b)
                for _ in range(size):
                    new = [0]*(D+1)
                    for j, v in coeff.items():
                        for i in range(D-j+1):
                            new[i+j] += poly[i]*v
                    poly = new
            counts[t] = sum(comb(C,b+t)*comb(E,b)*poly[D-2*b-t]
                            for b in range(max(0,-t), min(E,C-t)+1)
                            if 0 <= D-2*b-t <= D)
        assert s*(A+B)+(r-s)*(F+H)+C+E == 2*D-1
        assert sum(counts.values()) == 0
        print("COUNTEREXAMPLE", dict(p=p,r=r,D=D,k=D//p,s=s,w=w,
              A1=A,B1=B,A2=F,B2=H,C=C,E=E), "indexed N_D by t:", counts,
              flush=True)

    hist = Counter()
    best = None
    caps = [(a,b) for a in range(h+1) for b in range(h+1)]
    for s in range(1,r):
        u = r-s
        for A,B in caps:
            for F,H in caps:
                d = 2*D-1 - s*(A+B) - u*(F+H)
                if not 2 <= d <= 2*h or min(A,B,F,H) >= p-1:
                    continue
                cs = range(max(0,d-h), min(d,h)+1)
                x = folded(A,B,0,s,False)
                y = folded(F,H,0,u,True)
                if x & y:
                    hist["no diagonal needed"] += len(cs)*len(weights)
                    continue
                for C in cs:
                    E = d-C
                    if any((x << (2*j)) & y for j in range(1,min(C,E)+1)):
                        hist["balanced diagonal needed at t=0"] += len(weights)
                        continue
                    for w in weights:
                        for t,j in diagonal(C,E):
                            left = folded(A,B,(-t)%p,s,False)
                            right = folded(F,H,(-w*t)%p,u,True)
                            if (left << j) & right:
                                hist[abs(t)] += 1
                                if best is None or abs(t) > best[0]:
                                    best = (abs(t),s,w,A,B,F,H,C,E,t,j)
                                break
                        else:
                            verify(s,w,A,B,F,H,C,E)
                            return True
    print("EXHAUSTED", dict(p=p,m=m,r=r,D=D,k=D//p,length=2*D-1),
          "ordered parameter tuples:", sum(hist.values()),
          "first-hit histogram:", dict(hist),
          "hardest (|t|,s,w,A1,B1,A2,B2,C,E,t,diagonal_length):", best,
          flush=True)
    return False

for p,m in [(5,2),(5,3),(5,4),(7,2)]:
    if search(p,m):
        break
```
