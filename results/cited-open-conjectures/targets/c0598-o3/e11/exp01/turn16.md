```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import lru_cache
from time import monotonic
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
b1={};b2=[{},{}]
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    h=[0]*6
    for i,j in zip(p,p[1:]):h[i]|=1<<j;h[j]|=1<<i
    b1.setdefault(key(h,range(5)),set()).add(h[5]&31)
    b2[h[5]>>4&1].setdefault(key(h,range(4)),set()).add((h[4]&15,h[5]&15))
def groups(u,cols,S):
    a=[u]
    for i in S:a=[q&~cols[i] for q in a]+[q&cols[i] for q in a]
    return a
@lru_cache(maxsize=256)
def traces(h):
    n=len(h)
    if not n:return (0,)
    old=traces(tuple(v%(1<<(n-1)) for v in h[:-1]))
    T=old+tuple(v|(1<<(n-1)) for v in old)
    u=(1<<len(T))-1
    cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
    for s in cb(range(n-1),4):
        S=s+(n-1,);bad=b1.get(key(h,S))
        if bad:
            g=groups(u,cols,S)
            for a in bad:u &= ~g[a]
    return tuple(T[i] for i in bits(u))
def components(h,S):
    out=[]
    while S:
        a=S&-S
        while True:
            b=a
            for i in bits(a):b|=S&h[i]
            if a==b:break
            a=b
        out.append(a);S &= ~a
    return out

class Core:
    def __init__(self,h,log):
        self.h=h;n=self.n=len(h);T=self.T=traces(h);nt=len(T);U=(1<<nt)-1
        self.s=Solver(name="g4");put=self.s.add_clause;top=nt
        def var():
            nonlocal top
            top+=1
            return top
        cols=[mask(i for i,t in enumerate(T) if t>>j&1) for j in range(n)]
        ok=[[U]*nt for _ in range(2)]
        for S in cb(range(n),4):
            k=key(h,S)
            if all(k not in b for b in b2):continue
            g=groups(U,cols,S)
            for e in range(2):
                f=[0]*16
                for a,b in b2[e].get(k,()):f[a]|=g[b]
                for a,v in enumerate(f):
                    if v:
                        for i in bits(g[a]):ok[e][i]&=~v
        for i in range(nt):
            for j in bits(((1<<i)-1)&~(ok[0][i]|ok[1][i])):put([-i-1,-j-1])
        R=self.R=[a|(1<<i)|(cols[i]<<n) for i,a in enumerate(h)]
        R.extend(t|((a|1<<i)<<n) for i,(t,a) in enumerate(zip(T,ok[1])))
        C=self.C=list(cr(range(n),3));idx=self.idx={c:i for i,c in enumerate(C)}
        nb=[tuple(bits(a|1<<i)) for i,a in enumerate(h)]
        M=self.M=[{idx[tuple(sorted(d))] for d in product(*(nb[i] for i in c))} for c in C]
        full=(1<<(n+nt))-1;W=self.W=[full&~(R[a]|R[b]|R[c]) for a,b,c in C]
        for j,c in enumerate(C):
            if len(set(c))<3:continue
            A=mask(c)
            if any(h[i]&A for i in c):continue
            L=[[i for i in range(n) if i not in c and h[i]&A==A^(1<<v)] for v in c]
            for B in product(*L):
                b=mask(B)
                if any(h[i]&b for i in B):continue
                W[j]&=~mask(r for r in bits(W[j]) if ((h[r] if r<n else T[r-n])&b).bit_count()==2)
        sv=self.sv=[{r:var() for r in bits(w)} for w in W]
        self.ds=[]
        for j,row in enumerate(sv):
            put(list(row.values()))
            if not W[j]&((1<<n)-1):self.ds.append((C[j],W[j]>>n))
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
        if log:
            for size in (5,6):
                for S in cb(range(n),size):
                    A=mask(S); co=components(h,A)
                    missed=mask(i for i,a in enumerate(h) if not (a|1<<i)&A)
                    u=U
                    for j in S:u &= ~cols[j]
                    if size==6:
                        if not missed and len(co)==1:
                            put([i+1 for i in bits(u)]);self.ds.append((None,u))
                    else:
                        for i,t in enumerate(T):
                            if not missed&~t and all(t&a for a in co):
                                put([-i-1]+[z+1 for z in bits(u&ok[0][i])])
        for i,v in enumerate(h):
            if not v:
                put([z+1 for z in bits(cols[i])]);self.ds.append((None,cols[i]))
    def find(self,req):
        n=self.n;pm=(1<<n)-1
        if any(r not in self.sv[self.idx[c]] for c,r in req):return "closed",None
        ass=[self.sv[self.idx[c]][r] for c,r in req]
        if not self.s.solve(assumptions=ass):
            co=set(self.s.get_core() or [])
            return "closed",tuple(z for z,a in zip(req,ass) if a in co)
        ds=list(self.ds)
        for c,r in req:
            for d in self.M[self.idx[c]]:
                a=self.W[d]&self.R[r]
                if not a&pm:ds.append((self.C[d],a>>n))
        best=None; cache={}
        for tag,D in sorted(set(ds),key=lambda p:(p[1].bit_count(),p[0] or (),p[1]))[:35]:
            live=[]
            for i in bits(D):
                lit=i+1 if tag is None else self.sv[self.idx[tag]][n+i]
                if lit not in cache:cache[lit]=self.s.solve(assumptions=ass+[lit])
                if cache[lit]:live.append(self.T[i])
                if best and len(live)>=len(best[1]):break
            else:
                best=(tag,tuple(live))
                if len(live)<=1:break
        return "split",best

def test(y,z,selected,log,seconds,depth):
    start=monotonic();h=add(add(add(cycle,42),64+y),z)
    dst=(0,1,6) if y==0 else (0,2,3)
    allreq=[((1,2,3),5),((0,2,4),6),((1,3,5),7),(dst,8)]
    req=[allreq[i] for i in selected]
    stack=[(h,req,())];openends=[];closed=0;splits=[]
    while stack and monotonic()-start<seconds:
        k,q,trail=stack.pop()
        g=Core(k,log)
        status,b=g.find(q);g.s.delete()
        if status=="closed":
            closed+=1
            if not trail:print("root UNSAT assumption core",y,z,selected,b,flush=True)
            continue
        if b is None or len(trail)>=depth or len(b[1])>7:
            openends.append((trail,b))
            break
        c,opts=b;splits.append((trail,c,opts))
        for t in reversed(opts):
            stack.append((add(k,t),q+([(c,len(k))] if c is not None else []),trail+(t,)))
    done=not stack and not openends
    print("weaken",y,z,"required indices",selected,"domination log",log,
          "proved exclusion",done,"closed",closed,"splits",splits[:8],
          "open example",openends[:1],"pending",len(stack),"sec",round(monotonic()-start,2),flush=True)
    return done

# Recheck known forbidden witnesses with NO original history first. A result
# with only states 2,3 is invariant under relabeling both alternating triples:
# in particular it applies when the original root is not the reflected root.
for y,z in [(0,128),(0,172),(21,162),(21,226)]:
    if test(y,z,[3],True,17,2):continue
    if test(y,z,[2,3],True,17,2):continue
    test(y,z,[1,2,3],True,17,2)
```
