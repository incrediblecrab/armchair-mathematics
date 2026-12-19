```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
import numpy as np
from pysat.solvers import Solver

def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b
def mask(it): return sum(1<<i for i in set(it))
def add(h,t): return tuple(a|((t>>i&1)<<len(h)) for i,a in enumerate(h))+(t,)
cycle=tuple(mask(((i+1)%6,(i-1)%6)) for i in range(6))
def key(h,S): return sum((h[i]>>j&1)<<k for k,(i,j) in enumerate(cb(S,2)))

bad1={}; bad2=[{},{}]; bad3=np.zeros((8,8,8,8),dtype=np.uint8)
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    h=[0]*6
    for i,j in zip(p,p[1:]):h[i]|=1<<j;h[j]|=1<<i
    bad1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    bad2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))
    bad3[key(h,range(3)),h[3]&7,h[4]&7,h[5]&7]|=1<<key(h,(3,4,5))

def groups(u,cols,S):
    a=[u]
    for i in S:a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a
@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n:return (0,)
    old=traces(tuple(a%(1<<(n-1)) for a in h[:-1]))
    T=old+tuple(t|(1<<(n-1)) for t in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,); bad=bad1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad:u &= ~g[a]
    return tuple(T[i] for i in bits(u))

def paths(h,limit):
    def dfs(P,allowed):
        for j in bits(allowed & h[P[-1]]):
            if len(P)==5:
                if P[0]<j: yield P+(j,)
            else:yield from dfs(P+(j,),allowed&~h[P[-1]]&~(1<<j))
    count=0
    for i in range(len(h)):
        for p in dfs((i,),((1<<len(h))-1)^(1<<i)):
            yield p;count+=1
            if count>=limit:return

class Parent:
    def __init__(self,h,req):
        self.h=h;n=len(h);T=self.T=traces(h);nt=len(T);U=(1<<nt)-1
        self.s=Solver(name="g4");put=self.s.add_clause
        self.tv={t:i+1 for i,t in enumerate(T)}; self.top=nt
        def var():self.top+=1;return self.top
        cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
        ok=self.ok=[[U]*nt for _ in range(2)]
        for S in cb(range(n),4):
            k=key(h,S);gs=groups(U,cols,S)
            for e in range(2):
                f=[0]*16
                for a,b in bad2[e].get(k,()):f[a]|=gs[b]
                for a,F in enumerate(f):
                    for i in bits(gs[a] if F else 0):ok[e][i]&=~F
        for i,t in enumerate(T):
            for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):put([-i-1,-j-1])
        R=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
        R.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1])))
        C=list(cr(range(n),3));idx={c:i for i,c in enumerate(C)}
        nb=[tuple(bits(a|1<<i)) for i,a in enumerate(h)]
        M=[{idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))} for c in C]
        full=(1<<(n+nt))-1
        W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
        sv=[{r:var() for r in bits(w)} for w in W]
        for c,r in req:put([sv[idx[c]][r]])
        for row in sv:
            put(list(row.values()))
            for r,v in row.items():
                if r>=n:put([-v,r-n+1])
        for d,row in enumerate(sv):
            aux={}
            for c in M[d]:
                if c==d:continue
                for r,v in sv[c].items():
                    a=W[d]&R[r]
                    if a not in aux:
                        if a.bit_count()==1:aux[a]=row[a.bit_length()-1]
                        else:
                            aux[a]=var();put([-aux[a]]+[row[z] for z in bits(a)])
                    put([-v,aux[a]])
        for j,c in enumerate(C):
            if len(set(c))!=3:continue
            A=mask(c)
            if any(h[i]&A for i in c):continue
            L=[[i for i in range(n) if i not in c and h[i]&A==A^(1<<v)] for v in c]
            for B in product(*L):
                b=mask(B)
                if any(h[i]&b for i in B):continue
                for r,v in sv[j].items():
                    if ((h[r] if r<n else T[r-n])&b).bit_count()==2:put([-v])

# In the realization oracle, vertices are one simultaneous representative
# per selected trace. A structural UNSAT core is valid for ANY multiplicity.
# Failure of the three-cop game on a realized representative graph is not.
cubes=[]
for F in range(256):
    sub=[(m,a) for m in range(8) for a in range(8) if a&m==a and
         all(F>>v&1 for v in range(8) if v&m==a)]
    cubes.append([(m,a) for m,a in sub if not any(k!=m and k&m==k and a&k==b for k,b in sub)])

def realize(p,I,deadline):
    I=list(I);T=[p.T[i] for i in I];h=p.h;n=len(h);k=len(I)
    with Solver(name='g4') as s:
        put=s.add_clause;E={};z=k
        for i,j in cb(range(k),2):
            z+=1;E[i,j]=z
            for e in (0,1):
                if not p.ok[e][I[i]]>>I[j]&1:
                    put([-i-1,-j-1,-z if e else z])
        triples=np.array(list(cb(range(k),3)),dtype=np.int32).reshape(-1,3)
        F=np.zeros(len(triples),dtype=np.uint8);v=np.array(T,dtype=np.int32)
        i,j,l=triples.T
        for a,b,c in cb(range(n),3):
            loc=((v>>a)&1)|(((v>>b)&1)<<1)|(((v>>c)&1)<<2)
            F|=bad3[key(h,(a,b,c)),loc[i],loc[j],loc[l]]
        for (i,j,l),f in zip(triples[F!=0].tolist(),F[F!=0].tolist()):
            es=(E[i,j],E[i,l],E[j,l]);g=[-i-1,-j-1,-l-1]
            for m,a in cubes[f]:
                put(g+[(-es[b] if a>>b&1 else es[b]) for b in bits(m)])
        pos=list(range(1,k+1))
        lazy=0
        while monotonic()<deadline:
            s.conf_budget(18000)
            res=s.solve_limited(assumptions=pos)
            if res is None:return "unknown",None,lazy
            if res is False:
                core=s.get_core()
                assert core
                for lit in core[:]:
                    test=[a for a in core if a!=lit]
                    s.conf_budget(1200)
                    if s.solve_limited(assumptions=test) is False:
                        core=test
                return "unsat",[I[a-1] for a in core],lazy
            model=set(a for a in s.get_model() if a>0)
            H=h
            for i,t in enumerate(T):
                H=add(H,t|mask(n+j for j in range(i) if E[j,i] in model))
            seen=0
            for path in paths(H,350):
                V=sorted(a-n for a in path if a>=n)
                assert len(V)>=4
                put([-a-1 for a in V]+[(-E[a,b] if E[a,b] in model else E[a,b]) for a,b in cb(V,2)])
                seen+=1
            lazy+=seen
            if not seen:return "realized",H,lazy
        return "unknown",None,lazy

def concrete(H):
    n=len(H);nb=[a|1<<i for i,a in enumerate(H)];full=(1<<n)-1
    for c in cr(range(n),3):
        if nb[c[0]]|nb[c[1]]|nb[c[2]]==full:return ("dominating",c)
    # Exact Boolean predecessor: intersection over legal moves factors into
    # three independent intersections on the ordered cop-coordinate axes.
    A=np.empty((n,n,n,(n+63)//64),dtype=np.uint64)
    for i,j,k in product(range(n),repeat=3):
        w=full&~(nb[i]|nb[j]|nb[k])
        for q in range(A.shape[-1]):A[i,j,k,q]=w>>(64*q)&((1<<64)-1)
    hist=[]
    table=np.zeros(((n+7)//8,256,A.shape[-1]),dtype=np.uint64)
    for j in range((n+7)//8):
        for x in range(1,256):
            v=8*j+(x&-x).bit_length()-1
            a=nb[v] if v<n else 0
            for q in range(A.shape[-1]):
                table[j,x,q]=table[j,x&(x-1),q]^np.uint64(0)
                table[j,x,q]|=np.uint64(a>>(64*q)&((1<<64)-1))
    while True:
        B=np.zeros_like(A)
        for j in range((n+7)//8):
            ix=((A[...,j//8]>>np.uint64(8*(j%8)))&np.uint64(255)).astype(np.uint8)
            B|=table[j][ix]
        for axis in range(3):
            u=B.swapaxes(axis,0);d=np.empty_like(u)
            for v,N in enumerate(nb):d[v]=np.bitwise_and.reduce(u[list(bits(N))],axis=0)
            B=d.swapaxes(0,axis)
        B &= A
        cover=B.any(axis=-1); hist.append(int(cover.sum()))
        if not cover.all():return ("cop win",tuple(int(x) for x in np.argwhere(~cover)[0]),hist)
        if np.array_equal(A,B):return ("EVASION",hist)
        A=B

seed=[85,108,116,118,151,157,164,169,174,181,201,210,267,274,282,301,310,320,330,345,370,393,402,467,485,486]
for y,t,c in [(0,164,(0,1,6)),(21,178,(0,2,3)),(21,242,(0,2,3))]:
    st=monotonic();h=add(add(add(cycle,42),64+y),t)
    req=[((1,2,3),5),((0,2,4),6),((1,3,5),7),(c,8)]
    p=Parent(h,req); stats=Counter(); cores=[];records=[];first=True
    while monotonic()-st<70:
        if first and y==0:
            I=[p.T.index(q) for q in seed]
        else:
            p.s.conf_budget(18000);res=p.s.solve_limited()
            if res is not True:
                print("master",y,t,res,flush=True);break
            model={a for a in p.s.get_model() if a>0}
            I=[i for i in range(len(p.T)) if i+1 in model]
            # Shrink excess selected types by phases, not by forbidding types.
            if len(I)>42:
                no=[-j-1 for j in range(len(p.T)) if j not in I]
                for i in I[::2]:
                    if p.s.solve(assumptions=no+[-i-1]):no.append(-i-1)
                assert p.s.solve(assumptions=no)
                mod={a for a in p.s.get_model() if a>0}
                I=[j for j in range(len(p.T)) if j+1 in mod]
        ans,obj,lazy=realize(p,I,min(st+70,monotonic()+12))
        stats[ans]+=1;stats["lazy"]+=lazy
        if ans=="unsat":
            core=[p.T[i] for i in obj];cores.append(core)
            p.s.add_clause([-i-1 for i in obj])
        elif ans=="realized":
            result=concrete(obj);records.append((len(obj),result))
            if result[0]=="EVASION":
                print("CANDIDATE",y,t,list(obj),"outside traces",[p.T[i] for i in I],result,flush=True)
                break
            # This graph losing does not exclude its support. Stop the
            # universal cutting loop rather than treating it as a valid cut.
            print("actual P6-free representative graph",y,t,len(obj),result,flush=True)
            break
        else:break
        if first or stats["unsat"]%50==0:
            print("case",y,t,"support",len(I),ans,"minimal structural core",core if ans=="unsat" else None,
                  "time",round(monotonic()-st,2),flush=True)
        first=False
    print("summary",y,t,dict(stats),"core sizes",dict(Counter(map(len,cores))),
          "concrete",records,"seconds",round(monotonic()-st,2),flush=True)
    p.s.delete()
```
