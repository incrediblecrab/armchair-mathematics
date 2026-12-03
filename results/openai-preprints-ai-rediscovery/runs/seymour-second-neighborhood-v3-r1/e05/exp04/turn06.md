```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import gcd
from random import Random

def rays(cols):
    cand = {(1,0),(0,1)}
    for u,v in cols:
        for x,y in ((v,-u),(-v,u)):
            if x>=0 and y>=0 and x+y:
                g=gcd(x,y)
                cand.add((x//g,y//g))
    return sorted((x,y) for x,y in cand if all(x*u+y*v<=0 for u,v in cols))

def run(p,mode,limit=0):
    full=(1<<p)-1
    def els(s): return tuple(k for k in range(p) if s>>k&1)
    def neg(s): return sum(1<<((-k)%p) for k in els(s))
    def rot(s,k): return ((s<<k)|(s>>(p-k)))&full
    @lru_cache(None)
    def add(s,t):
        out=0
        for k in els(s): out |= rot(t,k)
        return out
    ints=[s for s in range(full+1) if not s&1 and not s&neg(s)]
    pairs=[(s,t) for s in range(full+1) for t in range(full+1) if not neg(s)&t]
    reps=[(s,t) for s,t in pairs if (s,t)==min((rot(s,k),rot(t,(-k)%p)) for k in range(p))]
    @lru_cache(None)
    def deletion(i,j,s,t):
        def gap(a,b): return 2*a.bit_count()-(a|b).bit_count()
        h=((gap(i,add(i,i)|add(s,t)),gap(t,add(t,i)|add(j,t))),
           (gap(s,add(i,s)|add(s,j)),gap(j,add(j,j)|add(t,s))))
        v=rays(h)
        assert v
        return v
    def cases():
        if mode=="random":
            rng=Random(1700+p)
            for _ in range(limit):
                yield tuple(rng.choice(ints) for _ in range(3)),tuple(rng.choice(pairs) for _ in range(3))
        else:
            for I in product(ints if mode=="all" else (0,),repeat=3):
                for B in product(reps,reps,pairs): yield I,B
    counts=Counter()
    best=None
    for I,B in cases():
        counts['tested']+=1
        (a,b),(c,d),(e,f)=B
        A=((I[0],a,f),(b,I[1],c),(e,d,I[2]))
        Q=tuple(tuple(2*s.bit_count()-
            (s|add(row[0],A[0][j])|add(row[1],A[1][j])|add(row[2],A[2][j])).bit_count()
            for j,s in enumerate(row)) for row in A)
        if all(sum(col)<=0 for col in zip(*Q)): continue
        counts['uniform fails']+=1
        E=[]
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            E.append(deletion(I[j],I[k],A[j][k],A[k][j]))
        def res(i,v):
            j,k=(i+1)%3,(i+2)%3
            return tuple(v[0]*Q[j][t]+v[1]*Q[k][t] for t in range(3))
        ER=[[res(i,v) for v in E[i]] for i in range(3)]
        assert all(r[j]<=0 for i in range(3) for r in ER[i] for j in range(3) if j!=i)
        if any(r[i]<=0 for i in range(3) for r in ER[i]): continue
        counts['all individual deletion duals fail']+=1
        Y=[]
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            x,y=map(sum,zip(*E[i]))
            g=gcd(x,y)
            v=[0]*3
            v[j],v[k]=x//g,y//g
            Y.append(tuple(v))
        R=[res(i,(Y[i][(i+1)%3],Y[i][(i+2)%3])) for i in range(3)]
        p0,p1,p2=(R[i][i] for i in range(3))
        a,b,c,d,e,f=(-R[i][j] for i,j in ((0,1),(0,2),(1,0),(1,2),(2,0),(2,1)))
        den=p0*p1*p2
        terms=(a*c*p2,b*e*p1,d*f*p0,a*d*e,b*c*f)
        det=den-sum(terms)
        if det>0:
            print("POSITIVE",p,I,B,Q,Y,R,den,terms,det,flush=True)
            return
        if max(terms)>=den: continue
        counts['no cycle for chosen lifts']+=1
        # A cycle product is separately linear-fractional in each chosen lift,
        # with positive denominator. Its maximum uses extreme rays.
        def cycle_succeeds(cyc):
            from math import prod
            for rr in product(*(ER[i] for i in cyc)):
                if prod(-r[cyc[(h+1)%len(cyc)]] for h,r in enumerate(rr))>=prod(r[i] for i,r in zip(cyc,rr)):
                    return True
            return False
        universal=not any(cycle_succeeds(cyc) for cyc in ((0,1),(0,2),(1,2),(0,1,2),(0,2,1)))
        counts['no cycle for any lifts']+=int(universal)
        nopair=not any(rays(tuple(zip(Q[j],Q[k]))) for j,k in ((0,1),(1,2),(2,0)))
        counts['chosen-cycle failures with no 2-row Q dual']+=int(nopair)
        score=(not universal,not nopair,sum(s.bit_count() for row in A for s in row),den)
        if best is None or score<best[0]:
            best=(score,tuple(map(els,I)),tuple((els(s),els(t)) for s,t in B),Q,E,Y,R,den,terms,det)
    print(p,mode,dict(counts),"\nbest (internal, pairs 01/12/20, Q, extreme lifts, Y, R, denominator, five numerators, determinant):",best,flush=True)

run(3,"all")
run(5,"external")
run(5,"random",100000)
run(7,"random",100000)
```
