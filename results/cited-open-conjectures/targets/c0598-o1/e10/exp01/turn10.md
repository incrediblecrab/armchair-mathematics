```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from collections import Counter
from functools import lru_cache
from pysat.solvers import Solver
import time

# Require all used exterior types to coexist: one representative per present
# type must induce a P6-free graph together with the seed. The robber still
# gets ALL pairwise possible moves, not just edges between the representatives.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def add(g,m):
    return tuple(x|(((m>>i)&1)<<len(g)) for i,x in enumerate(g))+(m,)

def paths(g,cap):
    out=set()
    def dfs(v,avail,used,k):
        opt=g[v]&avail
        if k==5:
            for z in bits(opt):
                out.add(used|(1<<z))
                if len(out)>=cap: break
        else:
            for z in bits(opt):
                dfs(z,avail&~g[v],used|(1<<z),k+1)
                if len(out)>=cap: break
    full=(1<<len(g))-1
    for v in range(len(g)):
        dfs(v,full^(1<<v),1<<v,1)
        if len(out)>=cap: break
    return out

def patterns(k):
    out={}
    for path in permutations(range(6)):
        if path[0]>path[-1]: continue
        def e(i,j): return int(abs(path.index(i)-path.index(j))==1)
        key=sum(e(i,j)<<a for a,(i,j) in enumerate(cb(range(k),2)))
        x=sum(e(i,k)<<i for i in range(k))
        if k==5: out.setdefault(key,set()).add(x)
        else:
            y=sum(e(i,5)<<i for i in range(k))
            out.setdefault(key,{}).setdefault((e(4,5),x),set()).add(y)
    return out
P,Q=patterns(5),patterns(4)

def blocks(g,k,T,I,U):
    for sub in cb(range(len(g)),k):
        key=sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(cb(sub,2)))
        if key in T:
            b=[U]
            for v in sub: b=[x&~I[v] for x in b]+[x&I[v] for x in b]
            yield b,T[key]

def arena(g):
    n=len(g)
    U=(1<<(1<<n))-1
    I=[U//((1<<(1<<i))+1)<<(1<<i) for i in range(n)]
    V=I[0]|I[1]|I[2]|I[3]
    for b,f in blocks(g,5,P,I,U):
        for x in f: V&=~b[x]
    T=list(bits(V))
    U=(1<<len(T))-1
    I=[sum(1<<j for j,t in enumerate(T) if t>>v&1) for v in range(n)]
    E=[[U]*len(T) for _ in range(2)]
    for b,f in blocks(g,4,Q,I,U):
        for (edge,x),ys in f.items():
            bad=0
            for y in ys: bad|=b[y]
            if bad:
                ok=~bad
                for j in bits(b[x]): E[edge][j]&=ok
    N=[(g[v]|(1<<v))|(I[v]<<n) for v in range(n)]
    N += [t|((e|(1<<j))<<n) for j,(t,e) in enumerate(zip(T,E[1]))]
    H=[tuple(bits(row|(1<<v))) for v,row in enumerate(g)]
    C=list(cr(range(n),3))
    J={c:j for j,c in enumerate(C)}
    M=[tuple(sorted({J[tuple(sorted(t))] for t in product(*(H[i] for i in c))})) for c in C]
    U=(1<<len(N))-1
    S=[U&~(N[i]|N[j]|N[k]) for i,j,k in C]
    while all(S):
        cache={}
        for s in set(S):
            d=0
            for j in bits(s):
                d|=N[j]
                if d==U: break
            cache[s]=d
        dil=[cache[s] for s in S]
        new=[]
        for mv,s in zip(M,S):
            for j in mv:
                s&=dil[j]
                if not s: break
            new.append(s)
        if new==S: break
        S=new
    return T,E,N,C,J,M,S

D=tuple(range(4))
pairs=list(cb(D,2))
holes=[tuple(j for j in D if j!=i) for i in D]
def graph(code):
    return tuple(sum(1<<(j if i==v else i) for a,(i,j) in enumerate(pairs)
                     if v in (i,j) and code>>a&1) for v in D)
def perm(code,p):
    return sum(((code>>pairs.index(tuple(sorted((p[i],p[j])))))&1)<<a
               for a,(i,j) in enumerate(pairs))

def test(g,deadline):
    n=len(g)
    T,E,N,C,J,M,S=arena(g)
    if not all(S) or any(not(S[J[c]]>>(4+i)&1) for i,c in enumerate(holes)):
        return "trace UNSAT",()
    nv=len(T)
    def fresh():
        nonlocal nv
        nv+=1
        return nv
    with Solver(name='g4') as sat:
        clause=sat.add_clause
        for i in range(len(T)):
            for j in range(i):
                if not ((E[0][i]|E[1][i])>>j&1):
                    clause([-i-1,-j-1])
        W=[]
        for s in S:
            w={z:fresh() for z in bits(s)}
            clause(list(w.values()))
            for z,v in w.items():
                if z>=n: clause([-v,z-n+1])
            W.append(w)
        for i,c in enumerate(holes): clause([W[J[c]][4+i]])
        edgevar={}
        supp={}
        npaths=0
        rounds=0
        last=None
        while time.monotonic()<deadline:
            rounds+=1
            if not sat.solve():
                return "UNSAT",(rounds,len(supp),npaths)
            model={v for v in sat.get_model() if v>0}
            L=[i for i in range(len(T)) if i+1 in model]
            active=[sum(1<<z for z,v in w.items() if v in model) for w in W]
            last=(len(L),sum(m.bit_count() for m in active))
            changed=False
            for j,m in enumerate(active):
                for z in bits(m):
                    f=W[j][z]
                    for k in M[j]:
                        if active[k]&N[z]: continue
                        key=(k,z)
                        if key not in supp:
                            a=fresh()
                            supp[key]=a
                            clause([-a]+[W[k][u] for u in bits(S[k]&N[z])])
                        clause([-f,supp[key]])
                        changed=True
            # One representative per selected type. Extra copies may exist.
            # A forbidden path gives a globally valid guarded SAT clause.
            rows=list(g)+[0]*len(L)
            for x,i in enumerate(L,n):
                rows[x]=T[i]
                for v in bits(T[i]): rows[v]|=1<<x
                for y,j in enumerate(L[:x-n],n):
                    if not(E[0][i]>>j&1):
                        val=True
                    elif not(E[1][i]>>j&1):
                        val=False
                    else:
                        val=edgevar.get((j,i),0) in model
                    if val:
                        rows[x]|=1<<y
                        rows[y]|=1<<x
            bad=paths(rows,240)
            for mask in bad:
                ext=[v for v in bits(mask) if v>=n]
                block=[-1-L[v-n] for v in ext]
                for x,y in cb(ext,2):
                    i,j=L[x-n],L[y-n]
                    if (E[0][i]&E[1][i])>>j&1:
                        if (i,j) not in edgevar: edgevar[i,j]=fresh()
                        v=edgevar[i,j]
                        block.append(-v if rows[x]>>y&1 else v)
                clause(block)
            npaths+=len(bad)
            if not changed and not bad:
                # The representative graph is a concrete object, so compute
                # its full game, independently of the abstract SAT result.
                h=tuple(rows)
                assert not paths(h,1)
                HH=[t|(1<<i) for i,t in enumerate(h)]
                CC=list(cr(range(len(h)),3))
                loc={c:j for j,c in enumerate(CC)}
                ss=[((1<<len(h))-1)&~(HH[i]|HH[j]|HH[k]) for i,j,k in CC]
                counts=[sum(x.bit_count() for x in ss)]
                while all(ss):
                    cache={}
                    for s in set(ss):
                        d=0
                        for z in bits(s): d|=HH[z]
                        cache[s]=d
                    dil=[cache[s] for s in ss]
                    new=[]
                    for c,s in zip(CC,ss):
                        for cp in product(*(bits(HH[i]) for i in c)):
                            s&=dil[loc[tuple(sorted(cp))]]
                            if not s: break
                        new.append(s)
                    counts.append(sum(x.bit_count() for x in new))
                    if new==ss: break
                    ss=new
                return ("concrete survivor" if all(ss) else "abstract only",
                        (len(h),rounds,len(supp),npaths,counts,
                         h if all(ss) else None))
        return "cutoff",(rounds,len(supp),npaths,last)

start=time.monotonic()
for d,center in [(15,1),(30,0),(7,0),(31,0),(63,0)]:
    stab=[p for p in permutations(D) if perm(d,p)==d and p[center]==center]
    for e in range(64):
        H=graph(e)
        if H[center]!=(15^(1<<center)) or e!=min(perm(e,p) for p in stab): continue
        g=graph(d)
        for i in D: g=add(g,(1<<i)|((H[i]&((1<<i)-1))<<4))
        if paths(g,1): continue
        status,result=test(g,min(start+267,time.monotonic()+10))
        print("D,center,H",d,center,e,status,result,
              "sec",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>=267: break
    if time.monotonic()-start>=267: break
```
