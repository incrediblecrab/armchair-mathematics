```python
import os, sys, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="heptaflip_"))
src = r'''
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

def edge(a,b):
    return (a,b) if a<b else (b,a)

def rim(f):
    return {edge(a,b) for a,b in zip(f,f[1:]+f[:1])}

def seed(t):
    c=(0,1,2,5,6,3,4)
    fs=[c,c[::-1]]
    v,j=0,0
    for i in range(t-1):
        f=fs[j]
        h=f.index(v)
        x,y=f[h-1],f[(h+1)%7]
        z,a,b,u,q=range(7+5*i,12+5*i)
        fs[j]=f[:h]+(z,)+f[h+1:]
        j=len(fs)
        fs.extend([(x,v,a,b,u,q,z),(y,z,q,u,b,a,v)])
        v=q
    return tuple(fs)

def validate(fs):
    ds=[(u,v) for f in fs for u,v in zip(f,f[1:]+f[:1])]
    assert all(len(f)==len(set(f))==7 for f in fs)
    assert len(ds)==len(set(ds)) and set(ds)=={(v,u) for u,v in ds}
    E={edge(u,v) for u,v in ds}
    n=len({u for u,v in ds})
    assert n-len(E)+len(fs)==2
    rot=defaultdict(dict)
    for f in fs:
        for i,v in enumerate(f):
            rot[v][f[i-1]]=f[(i+1)%7]
    for r in rot.values():
        u=next(iter(r)); seen=set()
        while u not in seen:
            seen.add(u); u=r[u]
        assert seen==set(r)
    seen={0}; todo=[0]
    while todo:
        v=todo.pop()
        for u in rot[v]:
            if u not in seen:
                seen.add(u); todo.append(u)
    assert seen==set(range(n))
    return E

def options(fs):
    ans=[]
    for i,j in combinations(range(len(fs)),2):
        f,g=fs[i],fs[j]
        I=set(f)&set(g)
        if not 2<=len(I)<=6: continue
        starts=[h for h in range(7) if f[h] in I and f[h-1] not in I]
        if len(starts)!=1: continue
        h=starts[0]; f=f[h:]+f[:h]
        p=f[:len(I)]
        if set(p)!=I: continue
        h=g.index(p[-1]); g=g[h:]+g[:h]
        if g[:len(I)]!=p[::-1]: continue
        C=(p[0],)+g[len(I):]+(p[-1],)+f[len(I):]
        assert len(set(C))==len(C)
        h=len(C)//2
        old={edge(u,v) for u,v in zip(p,p[1:])}
        mid=p[1:-1]
        for k in range(1,h):
            d=C[k:]+C[:k]
            path=(d[0],)+mid+(d[h],)
            new={edge(u,v) for u,v in zip(path,path[1:])}
            faces=(d[:h+1]+mid[::-1],d[h:]+(d[0],)+mid)
            ans.append((i,j,faces,old-new,new-old))
    return ans

def faces_after(fs,ops,ids):
    out=list(fs)
    for s in ids:
        i,j,pair,_,_=ops[s]
        out[i],out[j]=pair
    return tuple(out)

def adjacency(n,E):
    A=[0]*n
    for u,v in E:
        A[u]|=1<<v; A[v]|=1<<u
    return A

def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m^=b

def short_cycle(A):
    for u,nu in enumerate(A):
        for v in bits(nu):
            common=nu&A[v]
            if common: return (u,v,(common&-common).bit_length()-1)
    for u,nu in enumerate(A):
        above=~((2<<u)-1)
        for a,b in combinations(bits(nu&above),2):
            for x in bits(A[a]&above&~(1<<b)):
                ys=A[b]&A[x]&above&~(1<<a)
                if ys: return (u,a,x,(ys&-ys).bit_length()-1,b)
    return ()

def independent(A):
    @lru_cache(None)
    def rec(m):
        if not m: return 0
        degree=-1
        for v in bits(m):
            d=(A[v]&m).bit_count()
            if d<=1: return (1<<v)|rec(m&~((1<<v)|A[v]))
            if d>degree: degree,s=d,v
        comp=front=m&-m
        while front:
            nxt=0
            for v in bits(front): nxt|=A[v]
            front=nxt&m&~comp
            comp|=front
        if comp!=m: return rec(comp)|rec(m^comp)
        b=1<<s
        x=b|rec(m&~(b|A[s])); y=rec(m^b)
        return x if x.bit_count()>=y.bit_count() else y
    ans=rec((1<<len(A))-1)
    rec.cache_clear()
    assert all(not A[v]&ans for v in bits(ans))
    return ans

def problem(fs):
    E=validate(fs); ops=options(fs)
    affected=defaultdict(list); add=defaultdict(list); rem=defaultdict(list)
    clauses=[]; top=len(ops)
    for s,(i,j,_,minus,plus) in enumerate(ops,1):
        affected[i].append(s); affected[j].append(s)
        for e in minus: rem[e].append(s)
        for e in plus: add[e].append(s)
    def exclusive(L):
        clauses.extend([-a,-b] for a,b in combinations(L,2))
    for L in affected.values(): exclusive(L)
    ev={}
    for e in sorted(E|set(add)):
        sources=add[e][:]
        if e in E:
            top+=1; default=top
            clauses.append([default]+rem[e])
            clauses.extend([-default,-r] for r in rem[e])
            sources.append(default)
        exclusive(sources)
        top+=1; ev[e]=top
        clauses.append([-top]+sources)
        clauses.extend([-s,top] for s in sources)
    return ops,ev,clauses

def search(fs,seconds):
    n=max(map(max,fs))+1; t=(n-2)//5; target=2*t+1
    ops,ev,clauses=problem(fs)
    potential=adjacency(n,ev)
    stats=Counter(); end=monotonic()+seconds
    with Solver(name='g4',bootstrap_with=clauses) as sat:
        while monotonic()<end:
            if not sat.solve(): return 'EXCLUDED',dict(stats)
            pos={i for i in sat.get_model() if i>0}
            E={e for e,v in ev.items() if v in pos}
            A=adjacency(n,E); cyc=short_cycle(A)
            if cyc:
                sat.add_clause([-ev[e] for e in rim(cyc)])
                stats['cycle'+str(len(cyc))]+=1
                continue
            S=independent(A); size=S.bit_count()
            stats['alpha'+str(size)]+=1
            if size<target:
                ids=[i for i in range(len(ops)) if i+1 in pos]
                out=faces_after(fs,ops,ids)
                assert E==validate(out) and not short_cycle(A)
                return 'HIT',dict(n=n,t=t,edges=sorted(E),faces=out,
                                  odd_girth=7,alpha=size,independent=list(bits(S)),
                                  margin=2*n-5*size)
            while S.bit_count()>target:
                v=max(bits(S),key=lambda u:(potential[u]&S).bit_count())
                S^=1<<v
            sat.add_clause([ev[e] for e in combinations(bits(S),2) if e in ev])
    return 'PARTIAL',dict(stats)

def enumerate_joint(fs):
    # Enumerate matchings of changed face pairs, not sequences of individual flips.
    E=validate(fs); ops=options(fs); n=max(map(max,fs))+1
    groups=defaultdict(list)
    for s,(i,j,*_) in enumerate(ops): groups[i].append((j,s))
    hist=Counter(); bad=Counter(); example={}
    def visit(i,used,ids):
        while i<len(fs) and used>>i&1: i+=1
        if i<len(fs):
            visit(i+1,used,ids)
            for j,s in groups[i]:
                if not used>>j&1:
                    visit(i+1,used|1<<j,ids+(s,))
            return
        edges=E.copy()
        for s in ids: edges-=ops[s][3]
        for s in ids:
            plus=ops[s][4]
            if edges&plus:
                bad['parallel']+=1; return
            edges|=plus
        A=adjacency(n,edges); cyc=short_cycle(A)
        if cyc: bad[len(cyc)]+=1; return
        val=independent(A).bit_count()
        hist[len(ids),val]+=1
        if val not in example:
            out=faces_after(fs,ops,ids)
            assert validate(out)==edges
            example[val]=out
    visit(0,0,())
    return hist,bad,example
'''
(work/"flip.py").write_text(src)
sys.path.insert(0,str(work))
import flip
print("Module for subsequent runs:",work,flush=True)
for t in (3,4):
    fs=flip.seed(t)
    h,b,ex=flip.enumerate_joint(fs)
    print("exhaustive seed joint choices",t,"(number changed,alpha):counts",
          sorted(h.items()),"rejected",dict(b),flush=True)
    if min(ex)<=2*t:
        f=ex[min(ex)]
        print("HIT faces",f,"edges",sorted(flip.validate(f)),"odd girth 7, alpha",min(ex))
        break
else:
    for t in range(3,13):
        fs=flip.seed(t)
        A=flip.adjacency(5*t+2,flip.validate(fs))
        assert not flip.short_cycle(A) and flip.independent(A).bit_count()==2*t+1
        start=time.monotonic()
        status,result=flip.search(fs,12)
        print("joint SAT",t,"options",len(flip.options(fs)),status,result,
              "seconds",round(time.monotonic()-start,2),flush=True)
        if status=="HIT": break
```
