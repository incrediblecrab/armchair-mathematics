```python
import os, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="sixcell28_"))
print("WORK", work, flush=True)
src = r'''
import itertools as it, math, pickle, sys, time
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import numpy as np

W = Path(__file__).parent
n = (1,3,5,5,7,7)
pairs = list(it.combinations(range(6),2))
bits = {p:i for i,p in enumerate(pairs)}
diag = lambda i: 14+i
exc = bits[2,3]
start = (0,1,4,9,14,21)
cell = [i for i in range(6) for _ in range(n[i])]
cm = [((1<<a)-1)<<s for a,s in zip(n,start)]
def et(u,v):
    a,b = sorted((cell[u],cell[v]))
    if a==b: return diag(a)
    if (a,b)==(2,3) and abs(u-v)==5: return 20
    return bits[a,b]
ET = [[et(u,v) if u!=v else -1 for v in range(28)] for u in range(28)]
def on(z,t):
    return (1-((z>>exc)&1)) if t==20 else ((z>>t)&1)
def verts(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b
def graph(z):
    return [sum(1<<v for v in range(28) if v!=u and on(z,ET[u][v])) for u in range(28)]
def components(S,g):
    out=[]
    while S:
        f=S&-S
        block=f
        while f:
            nbr=0
            for v in verts(f): nbr |= g[v]
            f=nbr&S&~block
            block |= f
        out.append(block)
        S ^= block
    return out

@lru_cache(None)
def smallgood(z):
    g=graph(z)
    @lru_cache(None)
    def pm(S):
        if not S: return True
        b=S&-S
        return any(pm(S^b^(1<<v)) for v in verts(g[b.bit_length()-1]&S))
    return pm((1<<14)-1)
def templates():
    Z=np.arange(1<<20,dtype=np.int32)
    lo=np.full(len(Z),28,np.int16); hi=np.zeros_like(lo)
    for i in range(6):
        d=np.zeros_like(lo)
        if i: d+=((Z>>diag(i))&1)*(n[i]-1)
        for j in range(6):
            if j==i: continue
            t=bits[tuple(sorted((i,j)))]
            if t==exc: d+=1+3*((Z>>t)&1)
            else: d+=n[j]*((Z>>t)&1)
        np.minimum(lo,d,out=lo); np.maximum(hi,d,out=hi)
    Z=Z[(lo>=16)&(lo!=hi)]
    labeled=len(Z)
    keep=np.ones(len(Z),bool)
    for s,t in [(1,0),(0,1),(1,1)]:
        perm=[0,1,2+s,3-s,4+t,5-t]
        Y=np.zeros_like(Z)
        for j,(a,b) in enumerate(pairs):
            Y|=((Z>>j)&1)<<bits[tuple(sorted((perm[a],perm[b])))]
        for i in range(1,6): Y|=((Z>>diag(i))&1)<<diag(perm[i])
        keep &= Z<=Y
    Z=Z[keep]
    sm=sum(1<<bits[a,b] for a,b in pairs if b<4) | sum(1<<diag(i) for i in (1,2,3))
    sg=np.array([smallgood(int(x)) for x in np.unique(Z&sm)],bool)
    ks=np.unique(Z&sm)
    g1=sg[np.searchsorted(ks,Z&sm)]
    g2=((Z>>bits[4,5])&1)!=0
    bothbad=Z[~g1&~g2]
    bothgood=Z[g1&g2]
    print("labeled eligible, swap-canonical, whole mismatch, both bad, both good:",
          labeled,len(Z),int((g1!=g2).sum()),len(bothbad),len(bothgood),flush=True)
    return bothbad,bothgood

# Signature: four ordinary occupancies, followed by left-only, right-only, both.
def sig(S):
    l=(S>>4)&31; r=(S>>9)&31
    return tuple((S&cm[i]).bit_count() for i in (0,1,4,5))+(
        (l&~r).bit_count(),(r&~l).bit_count(),(l&r).bit_count())
def rep(s):
    a,b,e,f,l,r,h=s
    ordinary=sum(((1<<v)-1)<<start[i] for i,v in zip((0,1,4,5),(a,b,e,f)))
    L=(1<<(h+l))-1
    R=((1<<h)-1)|(((1<<r)-1)<<(h+l))
    return ordinary|(L<<4)|(R<<9)
def prepare():
    global states, masks, ids, half, comp, transitions, forced, weight
    states=[]
    for a,b,e,f in it.product(range(2),range(4),range(8),range(8)):
        for l in range(6):
            for r in range(6-l):
                for h in range(6-l-r):
                    k=a+b+e+f+l+r+2*h
                    if k<=14 and not k%2: states.append((k,(a,b,e,f,l,r,h)))
    states.sort(); states=[s for k,s in states]; ids={s:i for i,s in enumerate(states)}
    masks=list(map(rep,states))
    half=np.array([i for i,m in enumerate(masks) if m.bit_count()==14],np.int32)
    comp=np.array([ids[sig(((1<<28)-1)^masks[i])] for i in half],np.int32)
    assert np.array_equal(comp[np.searchsorted(half,comp)],half)
    T=defaultdict(list); F=defaultdict(list)
    for i,S in enumerate(masks[1:],1):
        vv=list(verts(S)); u=vv[0]
        cnt=Counter((ET[u][v],ids[sig(S^(1<<u)^(1<<v))]) for v in vv[1:])
        seq=Counter()
        for (t,c),mult in cnt.items():
            key=(len(vv),t,mult)
            T[key+(seq[key],)].append((i,c))
            seq[key]+=1
        if len(vv)==14:
            # One comparison suffices for edges of the same type and child signature.
            for t,c in {(ET[x][y],ids[sig(S^(1<<x)^(1<<y))])
                        for x,y in it.combinations(vv,2)}:
                F[t].append((i,c))
    transitions=[(key,np.array(v,np.int32).T) for key,v in sorted(T.items())]
    forced=[(t,np.array(v,np.int32).T) for t,v in sorted(F.items())]
    weight=Counter(ET[u][v] for u,v in it.combinations(range(28),2))
    print("DP states through 14, half signatures:",len(states),len(half),flush=True)

def batch(Z):
    B=len(Z)
    active=np.array([on(Z,t) for t in range(21)],np.int32)
    p=np.zeros((len(states),B),np.int32); p[0]=1
    for (_,t,m,_),(r,c) in transitions:
        p[r]+=p[c]*(active[t]*m)
    good=p[half]>0
    ex=np.flatnonzero(np.all(good==(p[comp]>0),axis=0)&np.any(good,axis=0))
    if not len(ex): return []
    q=np.ascontiguousarray(p[:,ex])
    edgeflags=np.zeros(len(ex),np.int32)
    for t,(r,c) in forced:
        # In these extendable columns q[r]>0 already implies q[complement(r)]>0.
        found=np.any((q[r]==q[c])&(q[c]>0),axis=0)
        edgeflags|=(found*active[t,ex])<<t
    out=[]
    for j,b in enumerate(ex):
        z=int(Z[b]); fl=int(edgeflags[j])
        bad=np.flatnonzero(~good[:,b])
        con=-1
        if len(bad):
            g=graph(z)
            for h in bad:
                i=int(half[h])
                if len(components(masks[i],g))==1:
                    con=i; break
        E=sum(w for t,w in weight.items() if on(z,t))
        I=sum(w for t,w in weight.items() if fl&(1<<t))
        out.append((z,len(bad),con,fl,I,E))
    return out

def describe(rec):
    z,num,i,fl,I,E=rec
    print("z, bad signatures, connected bad index, forced mask, indispensable, edges:",rec)
    print("degrees:",[graph(z)[s].bit_count() for s in start])
    print("forced types:",[t for t in range(21) if fl&(1<<t)])
    if i>=0:
        S=masks[i]; g=graph(z); vv=list(verts(S))
        for size in range(1,7):
            for U in it.combinations(vv,size):
                cc=components(S^sum(1<<x for x in U),g)
                odd=[list(verts(x)) for x in cc if x.bit_count()%2]
                if len(odd)>=size+2:
                    print("connected half, barrier, odd components:",vv,U,odd)
                    return
        raise AssertionError("no barrier")

def run(limit=247):
    tm=time.monotonic()
    P,Q=templates()
    prepare()
    dest=W/"results.pkl"
    if dest.exists():
        with dest.open("rb") as f: done,records=pickle.load(f)
    else: done=[0,0]; records=[[],[]]
    for j,Z in enumerate((P,Q)):
        while done[j]<len(Z) and time.monotonic()-tm<limit:
            a=done[j]; sl=Z[a:a+128]
            records[j].extend(batch(sl)); done[j]+=len(sl)
            if a==0 or done[j]==len(Z) or done[j]%4096==0:
                print("group",j,"tested",done[j],"extendable",len(records[j]),"seconds",round(time.monotonic()-tm,1),flush=True)
        if done[j]<len(Z): break
    with dest.open("wb") as f: pickle.dump((done,records),f)
    for j in (0,1):
        R=records[j]
        print("group",j,"tested, extendable, paired bad, connected bad, minimal:",
              done[j],len(R),sum(x[1]>0 for x in R),sum(x[2]>=0 for x in R),sum(x[4]==x[5] for x in R))
        print("indispensable type histogram:",sorted(Counter(x[3].bit_count() for x in R).items()))
        if R:
            best=max(R,key=lambda x:(x[4]/x[5],x[2]>=0))
            describe(best)
            interesting=[x for x in R if x[2]>=0]
            if interesting and best[2]<0: describe(max(interesting,key=lambda x:x[4]/x[5]))
            for x in R:
                if x[4]==x[5] and x!=best: describe(x); break
    print("saved",dest,flush=True)
if __name__=="__main__": run()
'''
script=work/"search.py"
script.write_text(src)
exec(compile(src,str(script),"exec"),{"__file__":str(script),"__name__":"__main__"})
```
