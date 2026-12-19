```python
import itertools as it, math, time
from collections import defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
def edge(u,v):
    return ix[min(u,v),max(u,v)]

aut = list(nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
im = np.array([[1<<edge(f[u],f[v]) for f in aut] for u,v in E],np.uint32)
lut = np.zeros((3,1024,120),np.uint32)
for j in range(3):
    for x in range(1,1024):
        b=x&-x
        lut[j,x]=lut[j,x^b] | im[10*j+b.bit_length()-1]
def canon(xs):
    blocks=[]
    for i in range(0,len(xs),1024):
        q=xs[i:i+1024]
        blocks.append((lut[0,q&1023]|lut[1,(q>>10)&1023]|lut[2,q>>20]).min(axis=1))
    return np.unique(np.concatenate(blocks))

pair=[(1<<u)|(1<<v) for u,v in E]
I=[sum(1<<m for m in range(4096) if m&z!=z) for z in pair]
C=[sum(1<<m for m in range(4096) if (m&z).bit_count()==1) for z in pair]
bits=np.array([1<<e for e in range(30)],np.uint32)
reps=np.array([0],np.uint32)
jobs=defaultdict(list)
for k in range(1,7):
    more=reps[:,None]|bits
    keep=[]
    for s in map(int,canon(np.unique(more[more!=reps[:,None]]))):
        ii=cc=(1<<4096)-1
        one=two=three=0
        for e in range(30):
            if s>>e&1:
                ii &= I[e]; cc &= C[e]
                three |= two&pair[e]; two |= one&pair[e]; one |= pair[e]
        if not cc: continue
        keep.append(s)
        n=ii.bit_count()
        if (k,bool(three),n) in ((5,False,972),(5,True,1296),(6,True,972)):
            jobs[k,bool(three)].append(s)
    reps=np.array(keep,np.uint32)
assert [len(jobs[key]) for key in [(5,False),(5,True),(6,True)]]==[18,61,63]

cycles=[]
def dfs(P):
    u=P[-1]
    if len(P)>=3 and G.has_edge(u,P[0]):
        if P[1]<u:
            cycles.append(tuple(edge(v,w) for v,w in zip(P,P[1:]+P[:1])))
        return
    if len(P)<7:
        for v in G[u]:
            if v>P[0] and v not in P and not any(G.has_edge(v,w) for w in P[1:-1]):
                dfs(P+[v])
for u in G: dfs([u])
signed=[(tuple((e,1 if f>>j&1 else -1) for j,e in enumerate(c)),
         9*((f.bit_count()-1)//2)) for c in cycles
        for f in range(1,1<<len(c)) if f.bit_count()%2]

def data(s):
    D={e:(1,2,3) for e in range(30) if not s>>e&1}
    R={}
    for terms,b in signed:
        r=tuple(sorted((e,a) for e,a in terms if e in D))
        b-=4*sum(a for e,a in terms if e not in D)
        if sum(3 if a==1 else -1 for e,a in r)>b:
            R[r]=min(b,R.get(r,b))
    while True:
        old=D.copy()
        for r,b in R.items():
            low=sum(min(a*p for p in D[e]) for e,a in r)
            if low>b: return None,None
            for e,a in r:
                base=low-min(a*p for p in D[e])
                D[e]=tuple(j for j in D[e] if base+a*j<=b)
        if old==D: break
    return D,{r:b for r,b in R.items() if sum(max(a*p for p in D[e]) for e,a in r)>b}

def count(D,R):
    def bc(J,K,x):
        return x.reshape(tuple(len(D[j]) if j in K else 1 for j in J))
    fac={(e,):np.ones(len(D[e]),np.int64) for e in D}
    for r,b in R.items():
        J=tuple(e for e,a in r)
        good=sum(a*bc(J,(e,),np.array(D[e],np.int8)) for e,a in r)<=b
        fac[J]=fac.get(J,1)*good
    left=set(D)
    while left:
        def sc(e):
            return tuple(sorted(set().union(*(K for K in fac if e in K))))
        e=min(left,key=lambda j:(math.prod(len(D[i]) for i in sc(j)),j))
        J=sc(e)
        t=np.ones(tuple(len(D[i]) for i in J),np.int64)
        for K in list(fac):
            if e in K: t*=bc(J,K,fac.pop(K))
        K=tuple(i for i in J if i!=e)
        fac[K]=fac.get(K,1)*t.sum(axis=J.index(e))
        left.remove(e)
    return int(fac[()])

def certify(s,D,R):
    with Solver(name="g4") as out, Solver(name="g4") as inn:
        lo=lambda e:2*e+1
        hi=lambda e:2*e+2
        for e,ds in D.items():
            out.add_clause([-lo(e),-hi(e)])
            if 1 not in ds: out.add_clause([-lo(e)])
            if 2 not in ds: out.add_clause([lo(e),hi(e)])
            if 3 not in ds: out.add_clause([-hi(e)])
        def threshold(r,b,lower,g=0):
            # Forbid the upward (or downward) orthants whose minimal
            # (or maximal) violating tuple has sum exactly b+1 (or b-1).
            if lower:
                r=tuple((e,-a) for e,a in r); b=-b
            for vals in it.product(*(D[e] for e,a in r)):
                if sum(a*j for (e,a),j in zip(r,vals))!=b+1: continue
                cl=[-g] if g else []
                for (e,a),j in zip(r,vals):
                    if a==1 and j>min(D[e]): cl.append(lo(e) if j==2 else -hi(e))
                    if a==-1 and j<max(D[e]): cl.append(hi(e) if j==2 else -lo(e))
                out.add_clause(cl)
        for r,b in R.items(): threshold(r,b,False)

        # A hull vertex cannot be the midpoint of two eligible labels
        # on THIS skeleton. For a direction d on free p=2 coordinates,
        # at least one row r must have slack strictly less than |r.d|.
        # This omits no vertex, even if some nonvertices survive.
        free=[e for e in D if len(D[e])==3]
        rows=list(R)
        coeff=[dict(r) for r in rows]
        gates={}
        gid=it.count(61)
        ndir=0
        for k in (1,2,3):
            for J in it.combinations(free,k):
                for rest in it.product((-1,1),repeat=k-1):
                    ds=(1,)+rest
                    changes=[sum(c.get(e,0)*d for e,d in zip(J,ds)) for c in coeff]
                    if k>1 and not all(any(e in c and h==0
                                           for c,h in zip(coeff,changes)) for e in J):
                        continue
                    cl=[lit for e in J for lit in (lo(e),hi(e))]
                    taut=False
                    for i,h in enumerate(changes):
                        if not h: continue
                        r=rows[i]; b=R[r]-abs(h)+1
                        if (i,b) not in gates:
                            low=sum(min(a*j for j in D[e]) for e,a in r)
                            if low>=b:
                                gates[i,b]=0
                            else:
                                g=gates[i,b]=next(gid)
                                threshold(r,b,True,g)
                        if gates[i,b]==0:
                            taut=True; break
                        cl.append(gates[i,b])
                    if not taut:
                        out.add_clause(cl); ndir+=1

        nv=it.count(1)
        X=[[next(nv) for _ in range(7)] for _ in range(12)]
        def le(xs,k,g=0):
            for sub in it.combinations(xs,k+1):
                inn.add_clause(([-g] if g else [])+[-i for i in sub])
        for xs in X:
            le(xs,3); le([-i for i in xs],4)
        u,v=E[(s&-s).bit_length()-1]
        for j in range(7):
            inn.add_clause([X[u][j] if j<3 else -X[u][j]])
            inn.add_clause([X[v][j] if 3<=j<6 else -X[v][j]])
        guard={}
        for e,(u,v) in enumerate(E):
            if e not in D:
                for x,y in zip(X[u],X[v]): inn.add_clause([-x,-y])
            else:
                ov=[]
                for x,y in zip(X[u],X[v]):
                    z=next(nv); ov.append(z)
                    for cl in ([-z,x],[-z,y],[-x,-y,z]): inn.add_clause(cl)
                for h in (1,2):
                    g=guard[e,"L",h]=next(nv); le([-z for z in ov],7-h,g)
                    g=guard[e,"H",h]=next(nv); le(ov,h,g)
        nc=0
        while out.solve():
            if nc%128==0 and time.monotonic()-start>252:
                return None,ndir
            M=set(out.get_model())
            p=[4 if e not in D else 1 if lo(e) in M else 3 if hi(e) in M else 2
               for e in range(30)]
            assert all(p[e] in D[e] for e in D)
            assert all(sum(a*p[e] for e,a in r)<=b for r,b in R.items())
            req=[]; pref=[]
            for e in D:
                j=p[e]
                if j<3: req.append(guard[e,"L",3-j])
                if j>1: req.append(guard[e,"H",4-j])
                if j==1: pref.append(guard[e,"H",2])
                if j==3: pref.append(guard[e,"L",1])
            inn.conf_budget(180)
            if not inn.solve_limited(assumptions=req+pref) and not inn.solve(assumptions=req):
                print("FRACTIONAL PRICING NEEDED",s,"".join(map(str,p)),flush=True)
                return None,ndir
            M=set(inn.get_model())
            colors=[sum(1<<j for j,x in enumerate(xs) if x in M) for xs in X]
            assert all(x.bit_count()==3 for x in colors)
            rs=[(colors[u]&colors[v]).bit_count() for u,v in E]
            assert all(3-p[e]<=rs[e]<=4-p[e] for e in range(30))
            out.add_clause([(-hi(e),lo(e),hi(e),-lo(e))[rs[e]] for e in D])
            nc+=1
        return nc,ndir

for key,skip in [((5,False),16),((6,True),0),((5,True),0)]:
    group=sorted(jobs[key])[skip:]
    N=W=B=O=0
    done=[]
    for s in group:
        D,R=data(s)
        n=count(D,R) if D is not None else 0
        nc,nd=certify(s,D,R) if n else (0,0)
        if nc is None: break
        orb=len(np.unique(np.bitwise_or.reduce(im[[i for i in range(30) if s>>i&1]],axis=0)))
        done.append(s)
        N+=n; W+=orb*n; O+=orb; B+=nc
        if len(done)==1 or len(done)%10==0:
            print("progress",key,len(done),"of",len(group),"S",s,"profiles",n,
                  "hull-cover boxes",nc,"midpoint directions",nd,
                  "seconds",round(time.monotonic()-start,1),flush=True)
    print("exact zero-gap",key,"starting offset",skip,"orbits",len(done),
          "labeled skeletons",O,"profiles over reps",N,"fully labeled profiles",W,
          "hull-cover color boxes",B,"last S",done[-1] if done else None,flush=True)
    if len(done)<len(group): break
```
