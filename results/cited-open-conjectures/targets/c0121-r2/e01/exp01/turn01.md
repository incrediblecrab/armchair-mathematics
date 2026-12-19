```python
from collections import defaultdict
from itertools import product
from math import comb
from time import monotonic

# Pack numerator exponents into disjoint bytes; no exponent reaches 255.
u = [1 << (8*j) for j in range(6)]
a,b,c,d,e,f = u
# Ptolemy: f*p68=d+1, d*p48=e*p68+c, e*p28=a*p48+b.
# Then a*p18=p28+1, b*p38=p28+p48, c*p58=p48+p68.
R = (a+e+d, a+e, a+c+f, b+d+f, e+d+f)
T = (e+d, e, 2*d, d, c+f)
V = (a+e+d, a+e, a+c+f, 2*e+d, 2*e, e+c+f, b+d+f)
W = (a+c, c+e, b+d, b+e)

def mul(P, shifts):
    H = defaultdict(int)
    for k,v in P.items():
        for w in shifts:
            H[k+w] += v
    return dict(H)

def unpack(k):
    return tuple((k >> (8*j)) & 255 for j in range(6))

def bn(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def G(z,r,s,t):
    A,B,C,D,E,F = z
    if min(z)<0: return 0
    m=r+s; N=m+t; h=A+B+C+E-m; L=m+C-F
    return (bn(t,h-L)*bn(h,C)*bn(N-F,D-N+h)*bn(r,F-C-B)
            *bn(s,L-A)*bn(A+B,A))

shifts = tuple(map(unpack,W))
best = [None]*6
stats = [0,0,0,0]   # objects, support points, nonzero slices, positive triples

def search(r,s,t):
    P={0:1}
    for terms,n in ((R,r),(V,s),(T,t),(W,1)):
        for _ in range(n):
            P=mul(P,terms)
    assert sum(P.values()) == 4*5**(r+t)*7**s
    def contributions(z):
        return [G(tuple(x-y for x,y in zip(z,w)),r,s,t) for w in shifts]
    keys=list(P)
    for k in (keys[0],keys[len(keys)//3],keys[len(keys)//2],keys[-1]):
        assert sum(contributions(unpack(k))) == P[k]
    stats[0]+=1; stats[1]+=len(P)
    den=(r,s+1,t+1,r+s+t,r+s+1,r+s+t)
    for j,step in enumerate(u):
        mask=255*step
        starts=set()
        current=best[j]
        for k,middle in P.items():
            left=P.get(k-step,0)
            if not left:
                line=k & ~mask
                if line not in starts:
                    starts.add(line)
                    continue
                kind="internal gap"
            else:
                right=P.get(k+step,0)
                if not right: continue
                stats[3]+=1
                top=middle*middle; bottom=left*right
                if current is None or top*current[1]<bottom*current[0]:
                    current=(top,bottom,(r,s,t),unpack(k),(left,middle,right))
                if top>=bottom: continue
                kind="log-concavity"
            line=k & ~mask
            nz=sorted(((i & mask)//step,v) for i,v in P.items() if (i & ~mask)==line)
            low,high=nz[0][0],nz[-1][0]
            vals=dict(nz)
            cert=[]
            for q in range(low,high+1):
                z=unpack(line+q*step)
                parts=contributions(z)
                assert sum(parts)==vals.get(q,0)
                cert.append((q-den[j],parts,sum(parts)))
            print("WITNESS",kind,"rst",(r,s,t),"direction","abcdef"[j],
                  "Laurent exponents (vary chosen direction)",
                  tuple(x-y for x,y in zip(unpack(line),den)),
                  "slice (Laurent q, four contributions, total)",cert,flush=True)
            return True
        stats[2]+=len(starts)
        best[j]=current
    return False

def run():
    start=monotonic()
    for N in range(13):
        for r in range(N+1):
            for s in range(N-r+1):
                if search(r,s,N-r-s): return
                if monotonic()-start>235:
                    print("cutoff after",(r,s,N-r-s))
                    return
        print("complete through total power",N,"cumulative counts",stats,flush=True)
run()
for j,rec in enumerate(best):
    print("closest positive triple","abcdef"[j],rec)
```
