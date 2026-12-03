```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from time import monotonic

# A7: all eligible pairs through degree 3, and all kernel-unpinned
# eligible pairs through degree 6, without sampling any slices.
n=7
N=n+3
bits=8
mask=(1<<bits)-1
E=tuple(1<<(bits*i) for i in range(n))
bias=128*sum(E)
def unpack(x):
    return tuple((((x+bias)>>(bits*i))&mask)-128 for i in range(n))
def edge(i,j):
    return min(i,j),max(i,j)
def cross(A,B):
    a,b=A; c,d=B
    return a<c<b<d or c<a<d<b

@lru_cache(None)
def triang(a,b):
    if b-a<=2: return ((),)
    out=[]
    for i in range(a+1,b):
        sides=tuple(s for s in ((a,i),(i,b)) if s[1]-s[0]>1)
        for L in triang(a,i):
            for R in triang(i,b):
                out.append(tuple(sorted(L+R+sides)))
    return tuple(out)

diags=tuple(D for D in combinations(range(N),2) if 1<D[1]-D[0]<N-1)
syms=[{D:edge((s*D[0]+k)%N,(s*D[1]+k)%N) for D in diags}
      for s in (1,-1) for k in range(N)]
def act(T,g):
    return tuple(sorted(g[x] for x in T))

def mul(F,G):
    if len(F)>len(G): F,G=G,F
    H={}
    for x,c in F.items():
        for y,b in G.items():
            z=x+y; H[z]=H.get(z,0)+c*b
    return H

def ptolemy(T,reverse=False):
    ix=dict(zip(T,E))
    @lru_cache(None)
    def f(A):
        a,b=A
        if b-a in (1,N-1): return {0:1}
        if A in ix: return {ix[A]:1}
        i,j=next(s for s in (T[::-1] if reverse else T) if cross(A,s))
        H=mul(f(edge(a,i)),f(edge(b,j)))
        for x,c in mul(f(edge(a,j)),f(edge(b,i))).items(): H[x]=H.get(x,0)+c
        return {x-ix[i,j]:c for x,c in H.items()}
    return f

def normalized(W):
    a=list(map(unpack,W))
    assert max(abs(z) for v in a for z in v)*6<120
    minima=tuple(map(min,zip(*a))); shift=sum(x*y for x,y in zip(minima,E))
    H={x-shift:c for x,c in W.items()}
    assert max(max(v)-min(v) for v in zip(*a))*6<mask-1
    return shift,H

stats=defaultdict(Counter)
maxima={}
cases=Counter()
seedreps=Counter()
for T in triang(0,N-1):
    seedreps[min(act(T,g) for g in syms)]+=1
assert len(seedreps)==82 and sum(seedreps.values())==1430

def scan(F,key,T,A,D,d,e,move,shift):
    cts=stats[key]; cts["products"]+=1
    nr,dr,w=maxima.get(key,(0,1,None))
    tr=eq=0; rows=len(F)*(n-len(move))
    for j in move:
        u=E[j]; keep=~(mask*u); starts=set()
        for x,c in F.items():
            l=F.get(x-u)
            if l is None:
                z=x&keep
                if z in starts:
                    digs=[(y//u)&mask for y in F if y&keep==z]
                    q0=min(digs)
                    print("GAP",T,A,D,d,e,j+1,unpack(z+q0*u+shift),
                          [F.get(z+q*u,0) for q in range(q0,max(digs)+1)],flush=True)
                    raise SystemExit
                starts.add(z)
                continue
            r=F.get(x+u)
            if r is None: continue
            tr+=1; num=l*r; den=c*c
            if num>den:
                print("LC",T,A,D,d,e,j+1,unpack(x+shift),(l,c,r),flush=True)
                raise SystemExit
            eq+=num==den
            if num*dr>nr*den: nr,dr,w=num,den,(T,A,D,d,e,j+1,unpack(x+shift),(l,c,r))
        rows+=len(starts)
    cts["rows"]+=rows; cts["triples"]+=tr; cts["equalities"]+=eq
    maxima[key]=nr,dr,w

start=monotonic()
for it,(T,orbsize) in enumerate(sorted(seedreps.items()),1):
    stab=[g for g in syms if act(T,g)==T]
    grade=tuple(((-1)**a+(-1)**b)//2 for a,b in T)
    kernel={i for i,x in enumerate(grade) if x}
    move=[j for j in range(n) if grade[j]==0]
    arcs={A:{i for i,t in enumerate(T) if cross(t,A)} for A in diags}
    reps={}
    for A,D in combinations(diags,2):
        I,J=arcs[A],arcs[D]
        if len(I&J)<2 or not I-J or not J-I or cross(A,D): continue
        key=min(act((A,D),g) for g in stab)
        pinned=not kernel<=(I|J)
        cases["labelled",pinned]+=orbsize
        assert key not in reps or reps[key]==pinned
        reps[key]=pinned
    pt=ptolemy(T); transformed={}
    for (A,D),pinned in sorted(reps.items()):
        cases["reps",pinned]+=1
        for arc in (A,D):
            if arc not in transformed:
                W=pt(arc)
                assert all(sum(x*y for x,y in zip(unpack(z),grade))==
                           ((-1)**arc[0]+(-1)**arc[1])//2 for z in W)
                transformed[arc]=normalized(W)
        g,U=transformed[A]; h,V=transformed[D]
        end=3 if pinned else 6
        layer={1:mul(U,V)}
        for deg in range(2,end+1):
            for d,F in layer.items():
                scan(F,(pinned,deg),T,A,D,d,deg-d,move,d*g+(deg-d)*h)
            if deg<end:
                layer={d:(mul(layer[d],V) if d==1 or (d<deg and len(V)<len(U))
                          else mul(layer[d-1],U)) for d in range(1,deg+1)}
    if it%20==0: print("completed seed reps",it,"seconds",round(monotonic()-start,1),flush=True)
assert cases["labelled",False]==4900 and cases["labelled",True]==30090
print("A7 geometry counts",dict(cases),flush=True)
print("Pinned: kernel nonzero on an uncrossed side, hence at most one total height per coefficient.")
for key,s in sorted(stats.items()):
    a,b,w=maxima[key]
    print("(pinned,degree)",key,dict(s),"max LR/C^2",str(Fraction(a,b)),flush=True)
print("Across representative products",dict(sum(stats.values(),Counter())),flush=True)
key=max(maxima,key=lambda k:Fraction(*maxima[k][:2]))
a,b,record=maxima[key]
T,A,D,d,e,J,center,triple=record
j=J-1; u=E[j]; x=sum(t*v for t,v in zip(center,E))
pt=ptolemy(T,True); F={0:1}
for W,power in ((pt(A),d),(pt(D),e)):
    for _ in range(power): F=mul(F,W)
row=sorted((unpack(y)[j],v) for y,v in F.items()
           if all(s==t for i,(s,t) in enumerate(zip(unpack(y),center)) if i!=j))
assert row and tuple(F[x+k*u] for k in (-1,0,1))==triple
print("Largest quotient, independently rebuilt exact whole row",str(Fraction(a,b)),record,row,flush=True)
```
