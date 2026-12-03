```python
from itertools import product
from functools import lru_cache
from math import gcd
from random import Random
from collections import Counter

def experiment(p):
    full=(1<<p)-1
    def els(s): return tuple(k for k in range(p) if s>>k&1)
    def rot(s,k): return ((s<<k)|(s>>(p-k)))&full
    def neg(s): return sum(1<<((-k)%p) for k in els(s))
    @lru_cache(maxsize=200000)
    def add(s,t):
        out=0
        while s:
            bit=s&-s
            out|=rot(t,bit.bit_length()-1)
            s^=bit
        return out
    def gap(s,t): return 2*s.bit_count()-(s|t).bit_count()
    def reduce(v):
        g=gcd(*v)
        return tuple(x//g for x in v)
    @lru_cache(None)
    def lifts(i,j,s,t):
        cols=((gap(i,add(i,i)|add(s,t)),gap(t,add(t,i)|add(j,t))),
              (gap(s,add(i,s)|add(s,j)),gap(j,add(t,s)|add(j,j))))
        candidates={(1,0),(0,1)}
        for u,v in cols:
            for x,y in ((v,-u),(-v,u)):
                if min(x,y)>=0 and x+y: candidates.add(reduce((x,y)))
        E=sorted((x,y) for x,y in candidates if all(x*u+y*v<=0 for u,v in cols))
        assert E
        if len(E)==1: return E
        l,h=E[0],E[-1]
        return sorted(set(E)|{reduce((s*l[0]+t*h[0],s*l[1]+t*h[1]))
                                for s,t in ((1,1),(1,2),(2,1),(1,3),(3,1))})
    rng=Random(31607+p)
    def cases():
        if p==3:
            sets=range(full+1)
            I=[s for s in sets if not s&1 and not s&neg(s)]
            B=[(s,t) for s in sets for t in sets if not (neg(s)&t)]
            reps=[(s,t) for s,t in B if (s,t)==min((rot(s,k),rot(t,(-k)%p)) for k in range(p))]
            for i,j,k in product(I,repeat=3):
                for (u,v),(x,y),(a,b) in product(reps,reps,B):
                    yield ((i,u,b),(v,j,x),(a,y,k))
        else:
            # Positive widths, no internal arcs. Include progressions and
            # arbitrary disjoint opposing sets, with a bias toward unequal widths.
            for n in range(50000):
                A=[[0]*3 for _ in range(3)]
                for i,j in ((0,1),(1,2),(2,0)):
                    m=rng.randrange(1,p)
                    h=rng.randrange(1,p-m+1)
                    if n%2:
                        seq=rng.sample(range(p),p)
                    else:
                        start=rng.randrange(p) if n%4==0 else 0
                        seq=[(start+k)%p for k in range(p)]
                    A[i][j]=sum(1<<z for z in seq[:m])
                    A[j][i]=neg(sum(1<<z for z in seq[m:m+h]))
                yield tuple(map(tuple,A))
    counts=Counter()
    best={}
    def record(label,score,record):
        if label not in best or score<best[label][0]: best[label]=(score,record)
    for A in cases():
        counts["cases"]+=1
        Q=tuple(tuple(gap(s,add(row[0],A[0][j])|add(row[1],A[1][j])|add(row[2],A[2][j]))
                      for j,s in enumerate(row)) for row in A)
        dense=all(A[i][i]==0 and all(A[i][j] for j in range(3) if j!=i) for i in range(3))
        if dense:
            # Conjectured universal weighted certificate on this entire subclass:
            # twice the diagonal magnitude covers the positive symmetric entries.
            assert all(-2*Q[i][i]>=sum(max(0,Q[i][j]+Q[j][i]) for j in range(3) if j!=i) for i in range(3))
            counts["dense checked"]+=1
        if max(map(sum,zip(*Q)))<=0: continue
        counts["column fails"]+=1
        if dense: counts["dense column fails"]+=1
        options=[]
        for i in range(3):
            j,k=(i+1)%3,(i+2)%3
            L=[(1,1)] if dense else lifts(A[j][j],A[k][k],A[j][k],A[k][j])
            opt=[]
            for x,y in L:
                r=tuple(x*Q[j][h]+y*Q[k][h] for h in range(3))
                assert max(r[j],r[k])<=0
                if r[i]>0:
                    v=[0]*3
                    v[j],v[k]=x,y
                    opt.append((r,tuple(v)))
            options.append(opt)
        if not all(options): continue
        counts["three positive diagonals possible"]+=1
        if dense: counts["dense three positive diagonals"]+=1
        complexity=sum(s.bit_count() for row in A for s in row)
        for choice in product(*options):
            R,Y=zip(*choice)
            u,v,w=(R[i][i] for i in range(3))
            a,b,c,d,e,f=(-R[i][j] for i,j in ((0,1),(0,2),(1,0),(1,2),(2,0),(2,1)))
            den=u*v*w
            terms=(a*c*w,b*e*v,d*f*u,a*d*e,b*c*f)
            delta=den-sum(terms)
            assert delta<=0,(p,A,Q,Y,R,delta)
            lam=reduce((v*w-d*f,a*w+b*f,a*d+b*v) if v*w>d*f else (0,w,d))
            dual=reduce(tuple(sum(lam[i]*Y[i][j] for i in range(3)) for j in range(3)))
            assert max(sum(dual[i]*Q[i][j] for i in range(3)) for j in range(3))<=0
            rec=(tuple(tuple(els(s) for s in row) for row in A),Q,Y,R,den,terms,delta,lam,dual)
            score=(complexity,sum(map(sum,Y)),den)
            record("positive-diagonal example",score,rec)
            if dense: record("dense positive-diagonal example",score,rec)
            if max(terms)<den: record("no single cycle for these lifts",score,rec)
    print("p",p,dict(counts))
    for label,(_,v) in best.items():
        print(label,"(A,Q,Y,R,den,terms,delta,lambda,dual):",v,flush=True)

for p in (3,5,7,11): experiment(p)
```
