```python
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from time import monotonic

# Exhaust the A9 geometries where distinct TOTAL heights can collide.
# Lift by h_p at a primitive kernel pivot, so distinct lifted terms above
# one exponent count distinct total heights, not merely different U/V splits.
n=9
N=n+3
limit=4
bits=8
E=tuple(1<<(bits*i) for i in range(n))
bias=128*sum(E)
tag=16
def unpack(x):
    return tuple((((x+bias)>>(bits*i))&255)-128 for i in range(n))
def edge(i,j):
    return (i,j) if i<j else (j,i)
def cross(A,B):
    a,b=A; c,d=B
    return a<c<b<d or c<a<d<b

@lru_cache(None)
def triang(a,b):
    if b-a<=2: return ((),)
    out=[]
    for i in range(a+1,b):
        add=tuple(D for D in ((a,i),(i,b)) if D[1]-D[0]>1)
        for L in triang(a,i):
            for R in triang(i,b):
                out.append(tuple(sorted(L+R+add)))
    return tuple(out)

diags=tuple(D for D in combinations(range(N),2) if 1<D[1]-D[0]<N-1)
syms=[{(a,b):edge((s*a+k)%N,(s*b+k)%N) for a,b in diags}
      for s in (-1,1) for k in range(N)]
def act(T,g): return tuple(sorted(g[x] for x in T))
seeds=Counter(min(act(T,g) for g in syms) for T in triang(0,N-1))
assert len(seeds)==733 and sum(seeds.values())==16796

def mul(F,G):
    if len(F)>len(G): F,G=G,F
    H={}
    for x,c in F.items():
        for y,b in G.items():
            z=x+y; H[z]=H.get(z,0)+c*b
    return H

def ptolemy(T,rev=False):
    ix=dict(zip(T,E))
    @lru_cache(None)
    def f(A):
        a,b=A
        if b-a in (1,N-1): return {0:1}
        if A in ix: return {ix[A]:1}
        i,j=next(s for s in (T[::-1] if rev else T) if cross(A,s))
        H=mul(f(edge(a,i)),f(edge(b,j)))
        for x,c in mul(f(edge(a,j)),f(edge(b,i))).items(): H[x]=H.get(x,0)+c
        return {x-ix[i,j]:c for x,c in H.items()}
    return f

def geometry(T):
    ix={s:i for i,s in enumerate(T)}; B=[[0]*n for _ in T]
    for a,b,c in combinations(range(N),3):
        S=((a,b),(b,c),(a,c))
        if all(D in ix or D[1]-D[0] in (1,N-1) for D in S):
            for D,F in zip(S,S[1:]+S[:1]):
                if D in ix and F in ix:
                    i,j=ix[D],ix[F]; B[i][j]=1; B[j][i]=-1
    return B

def path(T,A):
    a,b=A
    def order(i):
        u,v=T[i]
        if not a<u<b: u,v=v,u
        return (u-a)%N+(a-v)%N
    return tuple(sorted((i for i,D in enumerate(T) if cross(A,D)),key=order))

def lift(R,W,sg,B,cols):
    states=[(0,0),(1,cols[R[0]])]
    for i,j in zip(R,R[1:]):
        f=sg*B[i][j]; assert f in (-1,1)
        states=[(t,x+t*cols[j]) for s,x in states for t in (0,1) if f*(t-s)>=0]
    lifted=Counter(x for _,x in states)
    collapsed=Counter()
    for x,c in lifted.items(): collapsed[x//tag]+=c
    g=min(W)-min(collapsed)
    if {x+g:c for x,c in collapsed.items()}!=W: return None
    return {x+tag*g:c for x,c in lifted.items()}

stats=defaultdict(Counter)
best={}
def scan(Z,move,T,A,D,d,e):
    deg=d+e; C=stats[deg]
    C["products"]+=1
    F={}; multi=set()
    for y,c in Z.items():
        x,t=divmod(y,tag)
        assert t<=deg
        old=F.get(x,0)
        if old: multi.add(x)
        F[x]=old+c
    rows=len(F)*(n-len(move)); tr=eq=mtr=some=0
    bn,bd,cert=best.get((deg,False),(0,1,None))
    mn,md,mcert=best.get((deg,True),(0,1,None))
    for j in move:
        u=E[j]; keep=~(255*u); starts=set(); get=F.get
        for x,c in F.items():
            l=get(x-u)
            if l is None:
                key=(x+bias)&keep
                if key in starts:
                    row=sorted((unpack(y)[j],v) for y,v in F.items() if ((y+bias)&keep)==key)
                    print("GAP",T,A,D,d,e,j+1,unpack(x),row,flush=True)
                    raise SystemExit
                starts.add(key); continue
            r=get(x+u)
            if r is None: continue
            tr+=1; num=l*r; den=c*c
            if num>den:
                print("LC",T,A,D,d,e,j+1,unpack(x),(l,c,r),flush=True); raise SystemExit
            eq+=num==den
            if num*bd>bn*den:
                bn,bd,cert=num,den,(T,A,D,d,e,j,unpack(x),(l,c,r))
            if x in multi and x-u in multi and x+u in multi:
                mtr+=1
                if num*md>mn*den:
                    mn,md,mcert=num,den,(T,A,D,d,e,j,unpack(x),(l,c,r),
                        [sorted((t,Z[y*tag+t]) for t in range(deg+1) if y*tag+t in Z)
                         for y in (x-u,x,x+u)])
            if x in multi or x-u in multi or x+u in multi: some+=1
        rows+=len(starts)
    C.update(rows=rows,positive_triples=tr,equalities=eq,
             multifiber_at_least_one=some,multifiber_all_three=mtr,
             multifiber_coefficients=len(multi))
    best[deg,False]=(bn,bd,cert); best[deg,True]=(mn,md,mcert)

t0=monotonic(); labelled=reduced=0
for serial,(T,orbsize) in enumerate(sorted(seeds.items()),1):
    grade=tuple(((-1)**a+(-1)**b)//2 for a,b in T)
    kernel=sum(1<<i for i,k in enumerate(grade) if k); p=next(i for i,k in enumerate(grade) if k)
    move=[j for j,k in enumerate(grade) if not k]
    arcs={}
    for A in diags:
        I=sum(1<<i for i,t in enumerate(T) if cross(A,t))
        if I.bit_count()>=3: arcs[A]=I
    stab=[g for g in syms if act(T,g)==T]
    reps=set()
    for (A,I),(D,J) in combinations(arcs.items(),2):
        K=I&J
        if (K.bit_count()<2 or I==K or J==K or kernel&~(I|J) or cross(A,D)): continue
        labelled+=orbsize; reps.add(min(act((A,D),g) for g in stab))
    if not reps: continue
    B=geometry(T); pt=ptolemy(T); cols=[
        tag*sum(u*r[j] for u,r in zip(E,B))+(j==p) for j in range(n)]
    variables=sorted(set(x for pair in reps for x in pair))
    for sg in (1,-1):
        lifts={}
        for A in variables:
            W=pt(A)
            assert all(max(map(abs,unpack(x)))*limit<126 for x in W)
            Z=lift(path(T,A),W,sg,B,cols)
            if Z is None: break
            lifts[A]=Z
        if len(lifts)==len(variables): break
    assert len(lifts)==len(variables)
    for A,D in sorted(reps):
        reduced+=1; U,V=lifts[A],lifts[D]; layer={1:mul(U,V)}
        for deg in range(2,limit+1):
            for d,F in layer.items(): scan(F,move,T,A,D,d,deg-d)
            if deg<limit:
                layer={d:(mul(layer[d],V) if d==1 or (d<deg and len(V)<len(U))
                          else mul(layer[d-1],U)) for d in range(1,deg+1)}
    if serial%150==0:
        print("rep seeds traversed",serial,"seconds",round(monotonic()-t0,1),flush=True)
assert labelled==62496
print("A9 kernel-unpinned seed-pairs: labelled / representatives",labelled,reduced,flush=True)
for deg in sorted(stats):
    print("degree",deg,dict(stats[deg]),"max unrestricted / all-three-multifiber",
          *(str(Fraction(*best[deg,key][:2])) for key in (False,True)),flush=True)
print("totals",dict(sum(stats.values(),Counter())),flush=True)
deg=max(stats,key=lambda d:Fraction(*best[d,True][:2]))
num,den,record=best[deg,True]
T,A,D,d,e,j,center,want,parts=record
pt=ptolemy(T,True); F={0:1}
for arc,k in ((A,d),(D,e)):
    for _ in range(k): F=mul(F,pt(arc))
row=sorted((v[j],c) for x,c in F.items() if (v:=unpack(x))[:j]+v[j+1:]==center[:j]+center[j+1:])
assert tuple(dict(row)[center[j]+i] for i in (-1,0,1))==want
assert tuple(sum(c for t,c in L) for L in parts)==want
print("strongest all-three-multifiber triple: seed,arcs,powers,direction(1-based),center,coefficients,tagged parts,whole Ptolemy row",
      T,A,D,d,e,j+1,center,want,parts,row,"quotient",str(Fraction(num,den)),flush=True)
```
