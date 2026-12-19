```python
from itertools import combinations as cb, permutations, combinations_with_replacement as cwr
from collections import Counter, defaultdict
from math import prod, factorial
from random import Random

E=255
def m(*xs): return sum(1<<(i-1) for i in xs)
def sub(x,y): return x&y==x
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
fano={m(i,j,i^j) for i,j in cb(range(1,8),2)}
rk=[s.bit_count()-3+(2 if (E^s) in fano else min(3,(E^s).bit_count())) for s in range(256)]
cl=[s|sum(1<<j for j in range(8) if not s>>j&1 and rk[s|1<<j]==rk[s]) for s in range(256)]
F=[s for s in range(256) if cl[s]==s]
L,R,H=([s for s in F if rk[s]==k] for k in (2,3,4))
rh={r:[h for h in H if sub(r,h)] for r in R}
lr={l:[r for r in R if sub(l,r)] for l in L}
lh={l:[h for h in H if sub(l,h)] for l in L}
lrh={(l,h):[r for r in lr[l] if sub(r,h)] for l in L for h in lh[l]}
def C(t,k): return prod(range(t-k+1,t+1))//factorial(k)
def Qfull(z):
    Q=C(z[E]-1,4)-sum(C(z[h],4) for h in H)
    for r in R:
        c=z[r]; x=z[E]-sum(z[h] for h in rh[r]); y=len(rh[r])-1
        Q+=(1-x-y*c)*C(c,3)+y*C(c,4)
    for l in L:
        d=z[l]
        if d<2: continue
        x=z[E]-sum(z[r] for r in lr[l]); y=len(lr[l])-1
        uv=[(z[h]-sum(z[r] for r in lrh[l,h]),len(lrh[l,h])-1) for h in lh[l]]
        Q-=sum((t-1)*(C(x+y*t-1,2)-sum(C(u+v*t,2) for u,v in uv))
               for t in range(2,d+1))
    return Q

def minor(z,P,B,top=False):
    if P==B:
        assert top
        return 1
    d=rk[B]-rk[P]-1
    fs=sorted((f for f in F if f!=P and sub(P,f) and sub(f,B)),key=rk.__getitem__)
    y={}
    for f in fs: y[f]=z[f]-z[P]-sum(k for g,k in y.items() if sub(g,f))
    supp=[f for f in fs if y[f] and rk[f]>rk[P]+1]
    result=0
    for k in ([d] if top else range(d+1)):
        for seq in cwr(supp,k):
            ds=Counter(seq)
            def legal(gs):
                j=P
                for s in gs: j|=s
                return sum(ds[s] for s in gs)<rk[j]-rk[P]
            if all(legal(gs) for n in range(1,len(ds)+1) for gs in cb(ds,n)):
                result+=(1 if top else (-1)**(d+k))*prod(C(y[s],n) for s,n in ds.items())
    return result

def projected(z,T):
    gap=z[E]-z[T]; assert gap in (1,2)
    if gap==1: return 0
    out=minor(z,0,T,True)
    for S in F:
        I=S&T
        if S==E or I==S or z[S]-z[I]!=2: continue
        # The zero bundle on an empty intersection still has a length-zero
        # LLPP term. Thus a disjoint rank-two S also contributes at gap two.
        if rk[S]!=max(1,rk[I])+1: continue
        # Use the actual upper minor. In particular S disjoint from T is
        # not a rank-one extension of its intersection with T.
        out-=minor(z,0,I,True)*minor(z,S,E)
    return out

rng=Random(8172026)
checked=Counter()
for T in H:
    for gap in (1,2):
        for j in range(6):
            base={s:(rng.randrange(4) if rk[s]>=2 else 0) for s in F if sub(s,T)}
            base[T]=8-gap
            eligible=[s for s in F if not sub(s,T) and rk[s]>=2 and s!=E]
            seeds=[rng.sample(eligible,rng.randrange(1,9)) for _ in range(gap)]
            z={s:base[s&T]+sum(any(sub(u,s) for u in us) for us in seeds) for s in F}
            a,b=projected(z,T),Qfull(z)
            assert a==b,(lab(T),gap,a,b)
            checked[gap]+=1
print("corrected projection/full Euler comparisons",dict(checked),flush=True)

grp=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    p=[(u if i&1 else 0)^(v if i&2 else 0)^(w if i&4 else 0) for i in range(1,8)]+[8]
    grp.append([m(*(p[j] for j in range(8) if s>>j&1)) for s in range(256)])
left={t for t in cb(R,3) if all(rk[x|y]==5 for x,y in cb(t,2))}
reps=[]
while left:
    t=min(left)
    left-={tuple(sorted(g[x] for x in t)) for g in grp}
    anc=[]
    for A in F:
        X=tuple(A&x for x in t); G=tuple(cl[A|x] for x in t)
        if max(map(rk.__getitem__,X))<=2 and all(g&h==A for g,h in cb(G,2)):
            anc.append((A,X,G))
    if all(min(map(rk.__getitem__,X))==2 for A,X,G in anc): reps.append((t,*anc[0]))

from itertools import product
def states(t,A,X,G,v,h):
    e=sum(v)-8
    for x in product(*(range(e,c+1) for c in v)):
        for b in range(max(a+d for a,d in cb(x,2)),min(sum(x)-e,h)+1):
            for g in product(*(range(b+c-d,h+1) for c,d in zip(v,x))):
                if sum(g)-2*b<=8: yield dict([(A,b),*zip(t,v),*zip(X,x),*zip(G,g)])
for v in ((3,3,3),(3,3,4),(3,4,4)):
    counts=Counter()
    for t,A,X,G in reps:
        for vs in set(permutations(v)):
            gs=[g for g in grp if {g[x] for x in t}==set(t)]
            val=dict(zip(t,vs))
            if vs!=min(tuple(val[g[x]] for x in t) for g in gs): continue
            gs=[g for g in gs if all(val[g[x]]==val[x] for x in t)]
            for h in (4,5,6):
                gap=8-h
                local=list(states(t,A,X,G,vs,h))
                poss=set()
                for T in H:
                    for z in local:
                        if T in z and z[T]!=h: continue
                        if all(z.get(s&T,0 if rk[s&T]<2 else h)>=c-gap for s,c in z.items()):
                            poss.add(T); break
                while poss:
                    T=min(poss); poss-={g[T] for g in gs}
                    counts[h,T.bit_count()]+=1
    print(v,"heaviest T orbits after local tests by (h,|T|):",dict(sorted(counts.items())))
```

