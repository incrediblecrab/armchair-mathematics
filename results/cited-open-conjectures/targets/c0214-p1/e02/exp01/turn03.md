```python
from math import comb, lcm
from fractions import Fraction
from functools import cache
from time import monotonic

WMAX = 14
D = lcm(*range(1, 2*WMAX+1))
start = monotonic()

@cache
def weights(d):
    u = 0
    a = [0]*d
    for j in range(d, 0, -1):
        u += (-1)**(j-1)*comb(d,j)*(D//j)
        a[j-1] = u
    return tuple(a)

@cache
def single(w,e,r):
    return sum(c*comb(r+s+w-e,w-1) for s,c in enumerate(weights(w)))

@cache
def pair(w,e,r,i,b):
    v = 0
    for s,c in enumerate(weights(w+b)):
        A, B = r+s+w-e, r+s+b-1-e+i
        v += c*(comb(A,w-1)*comb(B,b)-comb(B,b-1)*comb(A,w))
    return v

def partitions(w):
    return [tuple(i for i in range(w,0,-1) if mask & (1<<(i-1)))
            for mask in range(1<<w)]

def inside(a,b):
    return len(a)<=len(b) and all(x<=y for x,y in zip(a,b))

def certificate(L,M):
    P = [x for x in partitions(L[0]) if inside(M,x) and inside(x,L)]
    ids = {x:i for i,x in enumerate(P)}
    edges = []
    for dst,x in enumerate(P):
        for j,b in enumerate(x):
            if j+1<len(x) and x[j+1]==b-1:
                continue
            y = x[:j]+((b-1,) if b>1 else ())+x[j+1:]
            if y in ids:
                edges.append((j,j+b,ids[y],dst))
    edges.sort()
    old = [0]*len(P)
    old[ids[M]] = 1
    cs = []
    for j in range(1,sum(L)-sum(M)+1):
        new = old.copy()
        for _,__,a,b in edges:
            new[b] += new[a]
        old = [a-b for a,b in zip(new,old)]
        cs.append(old[ids[L]])
    return cs,sum(Fraction((-1)**(j-1)*n,j) for j,n in enumerate(cs,1))

def scan(w):
    # Index 0: all connected, no empty rows, >=2 retained diagonals.
    # Index 1: the subset with at least one gap >1 in EACH boundary.
    counts, best, witness = [0,0], [None,None], [None,None]
    complete = True
    for L in partitions(w)[1<<(w-1):]:
        if monotonic()-start > 215:
            complete = False
            break
        e = len(L)
        jag = any(a-b>1 for a,b in zip(L,L[1:]))
        for p in range(e-1):
            m, r = e-p, e-p-1
            v = [0]+[pair(w,e,r,i,b) for i,b in enumerate(L[1:],2)]
            # Eliminate constant free columns backwards once per (L,p).
            # h is the signed functional on the remaining pair column.
            h = [0]*e
            for j in range(e-1,p,-1):
                h[j] = (-1)**(j-p-1)-sum(
                    h[i]*comb(L[i]-1+i-j,i-j) for i in range(j+1,e))
            if p%2:
                h = [-x for x in h]
            base = ((-1)**p*single(w,e,r) if m%2 else 0) + sum(
                h[i]*v[i] for i in range(p+1,e))
            if not p:
                counts[0] += 1
                if best[0] is None or base<best[0]:
                    best[0], witness[0] = base,(L,())
                continue

            def column(i,j,b):
                dx,dy = L[i]-b,i-j-1
                return comb(dx+dy,dy) if dx>=0 else 0

            proj, rest = [], []
            for j in range(p):
                proj.append([0]+[sum(h[i]*column(i,j,b) for i in range(p+1,e))
                                  for b in range(1,L[j+1]+1)])
                if j+1<p:
                    rest.append([()]+[tuple(column(i,j,b) for i in range(j+2,p+1))
                                      for b in range(1,L[j+1]+1)])

            # At the last fixed column the answer is z - q*proj[-1][b].
            # Prefix extrema test EVERY possible last part, without looping
            # over that part separately for each inner-partition prefix.
            g = proj[-1]
            mn, mx = [0,1], [0,1]
            for b in range(2,len(g)):
                mn.append(b if g[b]<g[mn[-1]] else mn[-1])
                mx.append(b if g[b]>g[mx[-1]] else mx[-1])
            pref = [0]*p
            def walk(j,prev,z,tail,gap):
                cap = min(prev-1,L[j+1])
                q = tail[0]
                if j==p-1:
                    arg = mx if q>=0 else mn
                    def record(k,c):
                        if c<=0:
                            return
                        counts[k] += c
                        b = arg[c]
                        val = z-q*g[b]
                        if best[k] is None or val<best[k]:
                            pref[j] = b
                            best[k], witness[k] = val,(L,tuple(pref))
                    record(0,cap)
                    if jag and p>=2:
                        record(1,cap if gap else min(cap,prev-2))
                    return
                for b in range(p-j,cap+1):
                    pref[j] = b
                    walk(j+1,b,z-q*proj[j][b],
                         tuple(x-q*y for x,y in zip(tail[1:],rest[j][b])),
                         gap or (j>0 and prev-b>1))
            walk(0,w+1,base,tuple(v[1:p+1]),False)
    print("width",w,"complete",complete,"seconds",round(monotonic()-start,1),
          flush=True)
    for k,name in enumerate(("all m>=2","both jagged m>=2")):
        print(name,"tested",counts[k],"minimum",Fraction(best[k],D),
              "witness",witness[k],flush=True)
    return complete,counts,best,witness

bench = {10:(62509,Fraction(1423,2558160)),
         11:(262003,Fraction(30773,116396280))}
for w in range(10,WMAX+1):
    complete,counts,best,witness = scan(w)
    if w in bench and complete:
        assert (counts[1],Fraction(best[1],D))==bench[w]
    if best[0]<=0:
        L,M = witness[0]
        cs,ref = certificate(L,M)
        assert ref==Fraction(best[0],D)
        print("Independent certificate:",L,M,ref,"strict chain counts:",cs,flush=True)
        break
    if not complete:
        break
```
