```python
from fractions import Fraction as F
from math import comb
from collections import Counter
import sympy as sp

def sign(a):
    return int(a > 0) - int(a < 0)

def qsign(a, b, n):
    # Exact sign of a+b*sqrt(n), including square n and exact cancellation.
    if not b:
        return sign(a)
    if not a or sign(a) == sign(b):
        return sign(b)
    return sign(a) * sign(a*a - n*b*b)

Bmat = sp.Matrix(5, 5, lambda i,j: comb(4,j)*sp.Rational(i,4)**j
                 * (1-sp.Rational(i,4))**(4-j))
inv = [[F(int(t.p), int(t.q)) for t in row] for row in Bmat.inv().tolist()]

stats = Counter()
failed, undecided, by_n = [], [], {}

def check(n):
    beta = F(n*comb(n,n//2), 2**n)
    M = 2*n*beta**2
    # tau=(beta+sqrt(n))*G/M, G=n^2-(k+r)^2.
    # |tau'| <= (beta+sqrt(n))/beta^2 < 1, so every knot guard is monotone.
    assert beta**2 > beta and (beta**2-beta)**2 > n
    before = stats.copy()
    for k in range(int(beta**2), n):
        lo, hi = max(F(0), beta**2-k), F(1)
        N = 2**k
        atoms = []
        for j in range(k+1):
            t = 2*j-k
            atoms.append((abs(t), 1 if t >= 0 else -1, comb(k,j)))
        # X has atoms c+s*r and weights w/N by symmetry of R_k.
        def guard(r,c,s):
            G = n*n-(k+r)**2
            return qsign(beta*G-M*(c+s*r), G, n)
        crossing = [(c,s) for c,s,w in atoms if guard(lo,c,s)*guard(hi,c,s)<0]
        def enclose(c,s,bits):
            a,b = lo,hi
            sa = guard(a,c,s)
            for _ in range(bits):
                v=(a+b)/2
                sv=guard(v,c,s)
                if not sv: return v,v
                if sa==sv: a=v
                else: b=v
            return a,b
        bits = 18
        while True:
            boxes = [(lo,lo)] + sorted(enclose(c,s,bits) for c,s in crossing) + [(hi,hi)]
            if all(left[1] < right[0] for left,right in zip(boxes,boxes[1:])):
                break
            bits *= 2
            assert bits <= 576
        stats["integer intervals"] += 1
        stats["interior knot roots"] += len(crossing)
        for left,right in zip(boxes,boxes[1:]):
            sample = (left[1]+right[0])/2
            active = [(c,s,w) for c,s,w in atoms if guard(sample,c,s)>0]
            inactive = [(c,s,w) for c,s,w in atoms if guard(sample,c,s)<0]
            assert len(active)+len(inactive)==len(atoms)
            W = sum(w for c,s,w in active)
            H0 = N*beta - sum(w*c for c,s,w in inactive)
            H1 = -sum(w*s for c,s,w in inactive)
            Z0 = sum(w*c*c for c,s,w in active)
            Z1 = sum(2*w*c*s for c,s,w in active)
            # P = N*M^2 * 2*tau*(beta-E f_tau(X)) on the true knot cell.
            # Certify its polynomial on the rational OUTER enclosure of that cell.
            def P(r):
                G = n*n-(k+r)**2
                J = 2*M*G*(H0+H1*r)
                K = W*G**2
                return (beta*J-(beta**2+n)*K-M**2*(Z0+Z1*r+W*r*r),
                        J-2*beta*K)
            stats["knot cells"] += 1
            work = [(left[0],right[1],0)]
            while work:
                a,b,depth=work.pop()
                vals=[P(a+(b-a)*i/4) for i in range(5)]
                if all(qsign(sum(t*v[0] for t,v in zip(row,vals)),
                             sum(t*v[1] for t,v in zip(row,vals)),n)>=0
                       for row in inv):
                    stats["certified leaves"] += 1
                    stats["max depth"] = max(stats["max depth"],depth)
                    continue
                witness = None
                for i,(A,B) in enumerate(vals):
                    r = a+(b-a)*i/4
                    if qsign(A,B,n)<0 and left[1]<=r<=right[0]:
                        witness=(n,k,r,A,B)
                        break
                if witness:
                    failed.append(witness)
                    stats["failed cells"] += 1
                    break
                if depth==26:
                    undecided.append((n,k,a,b))
                    stats["undecided cells"] += 1
                    break
                mid=(a+b)/2
                work.extend([(a,mid,depth+1),(mid,b,depth+1)])
    by_n[n] = (stats["knot cells"]-before["knot cells"],
               stats["failed cells"]-before["failed cells"],
               stats["undecided cells"]-before["undecided cells"])

for n in range(10,100,2):
    check(n)
    if n%20==18:
        print("through", n, dict(stats), flush=True)
print("Per n: (knot cells, negative cells, undecided cells)", by_n)
if failed:
    print("First exact negative witnesses (n,k,r,A,B); P(r)=A+B*sqrt(n):")
    for item in failed[:3]: print(*item)
    print("Retain for optimized tau:", [(n,k,str(r)) for n,k,r,A,B in failed])
if undecided: print("Unresolved enclosures:", undecided)
```
