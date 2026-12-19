```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22, Cadical195

start = monotonic()
deadline = start + 255
pat = (0,9,1,8,2,7,3,6,4,5)

# Two occupied arcs. At most 16 noncommon vertices see both common
# cliques, by the two red cliques containing the respective anchors.
# Retain exactly 22-p-q other vertices, assigning each to a common
# clique it misses completely. First test their linear placements.
@lru_cache(None)
def on_ten(zpos):
    d = {v:i for i,v in enumerate(zpos)}
    return tuple(tuple(tuple(sorted((d[i],d[j])))
                       for i,j in zip(path,path[1:]) if i in d and j in d)
                 for path in (pat, tuple(9-k for k in pat)))

def word(p,g):
    s=[]
    for h in range(p+1):
        s.extend(i for i,v in enumerate(g) if v==h)
        if h<p: s.append(-1-h)
    return tuple(s)

@lru_cache(None)
def constraints(p,g):
    m=len(g); e={ij:k for k,ij in enumerate(combinations(range(m),2),1)}
    seq=word(p,g)
    neg=[tuple(-e[tuple(sorted((t[k-1],t[k])))] for k in range(5))
         for t in combinations(range(m),5)]
    pos=set()
    for nz in range(10-p,min(10,m)+1):
        for zz in combinations(range(m),nz):
            for kk in combinations(range(1,p+1),10-nz):
                vs=set(zz)|{-i for i in kk}
                t=[x for x in seq if x in vs]
                zp=tuple(i for i,x in enumerate(t) if x>=0)
                for es in on_ten(zp):
                    if not es: return ((),)
                    pos.add(tuple(sorted(e[zz[i],zz[j]] for i,j in es)))
    return tuple(pos)+tuple(neg)

@lru_cache(None)
def gaps(p,m):
    if not m: return ((),)
    prev=set(gaps(p,m-1)); out=[]
    for t in sorted(prev):
        for h in range(t[-1] if t else 0,p+1):
            g=t+(h,)
            if not all(g[:k]+g[k+1:] in prev for k in range(m-1)): continue
            cls=constraints(p,g)
            if cls==((),): continue
            with Minisat22(bootstrap_with=cls) as s:
                if s.solve(): out.append(g)
    return tuple(out)

@lru_cache(None)
def profiles(p,m,inside):
    out=set()
    for g in gaps(p,m):
        s=word(p,g)
        for i in range(len(s)+1):
            for j in range(i,len(s)+1):
                forbidden=s[:i]+s[j:] if inside else s[i:j]
                if all(x>=0 for x in forbidden):
                    out.add((i,j-i,len(s)-j))
    return sorted(out)

@lru_cache(None)
def joined(p,q):
    out=set(); need=22-p-q
    for m in range(need+1):
        aa=profiles(p,m,True); bb=profiles(q,need-m,False)
        for a,b,c in aa:
            for x,y,z in bb: out.add((a+x,b+y,c+z))
    return sorted(out)

for p in (9,8,7,6):
    print("clique",p,"feasible gap words",
          [len(gaps(p,m)) for m in range(11)],flush=True)

branches={}
for p in range(6,10):
    for q in range(6,10):
        branches[p,q]=[(u,v) for u,v in combinations(range(40),2)
                       if u+v<=39 and p<=v-u-1 and q<=39-v+u]
gap_ex={}
def fits(u,v,profile):
    a,b,c=profile
    return a<=u and b<=v-u-1 and c<=39-v
for pq,ls in branches.items():
    poss=joined(*pq)
    gap_ex[pq]={uv for uv in ls if not any(fits(*uv,t) for t in poss)}
print("gap exclusions including newly swept size-six cliques:",
      [(pq,len(s),len(branches[pq])) for pq,s in gap_ex.items() if s],
      "elapsed",round(monotonic()-start,2),flush=True)

# For (9,p), ALL selected exceptions miss K_p, not K_9. Keep both
# anchors, both common cliques and all selected exceptions, in their
# true relative linear order. All cross-clique edges are OPTIONAL.
# A template uses 'H' for the 9-clique, 'K' for the smaller clique,
# 'Z' for an exception, 'a','b' for the anchors in increasing order.
@lru_cache(None)
def merge(z,h):
    return tuple(''.join('H' if i in idx else 'Z' for i in range(z+h))
                 for t in combinations(range(z+h),h) for idx in [set(t)])

def templates(p,inner):
    m=13-p
    for g in gaps(p,m):
        s=''.join('Z' if x>=0 else 'K' for x in word(p,g))
        for i in range(len(s)+1):
            for j in range(i,len(s)+1):
                A,B,C=s[:i],s[i:j],s[j:]
                if inner:
                    if 'K' in B: continue
                    pr=(len(A),len(B)+9,len(C))
                    for b in merge(len(B),9): yield pr,A+'a'+b+'b'+C
                else:
                    if 'K' in A+C: continue
                    for k in range(10):
                        pr=(len(A)+k,len(B),len(C)+9-k)
                        for a in merge(len(A),k):
                            for c in merge(len(C),9-k):
                                yield pr,a+'a'+B+'b'+c

class Projection:
    def __init__(self,n):
        self.n=n
        self.s=s=Cadical195()
        self.edges=edges=list(combinations(range(n),2))
        self.e=e={ij:k for k,ij in enumerate(edges,1)}
        v=len(edges)
        def new():
            nonlocal v
            v+=1
            return v
        add=s.add_clause
        W={(i,j):new() for i,j in edges if j-i>=2}
        for i,h,j in combinations(range(n),3):
            add([-e[i,h],-e[h,j],W[i,j]])
            if h-i>=2 and j-h>=2: add([-W[i,h],-W[h,j],-e[i,j]])
        L,R={},{}
        for width in range(1,n):
            for i in range(n-width):
                j=i+width
                for d,opp,left in ((L,R,True),(R,L,False)):
                    old=(i,j-1) if left else (i+1,j)
                    flip=(i+1,j) if left else (i,j-1)
                    for k in range(2,min(10,width+1)+1):
                        rhs=[] if k==10 else [new()]
                        if rhs: d[i,j,k]=rhs[0]
                        if (*old,k) in d: add([-d[*old,k],*rhs])
                        if k==2: add([e[i,j],*rhs])
                        elif (*flip,k-1) in opp: add([e[i,j],-opp[*flip,k-1],*rhs])
        self.top=v

    def query(self,t,budget):
        s=self.s
        a,b=t.index('a'),t.index('b')
        H=[i for i,x in enumerate(t) if x=='H']
        K=[i for i,x in enumerate(t) if x=='K']
        Z=[i for i,x in enumerate(t) if x=='Z']
        def e(x,y): return self.e[min(x,y),max(x,y)]
        # Projected assumptions only. Guard all nonunit restrictions
        # on this template, so the shared solver never mixes layouts.
        self.top+=1
        g=self.top
        ass=[g,e(a,b)]
        for x in H+K: ass.extend([e(a,x),e(b,x)])
        for xs in (H,K):
            ass.extend(-e(x,y) for x,y in combinations(xs,2))
        ass.extend(-e(x,y) for x in Z for y in K)
        for x in Z: s.add_clause([-g,-e(a,x),-e(b,x)])
        # Strengthen with the actual K9+one-vertex path clauses. Each
        # reduces to one or two incident edges, depending on its gap.
        for x in K+Z+[a,b]:
            q=sorted(H+[x])
            for seq in (pat,tuple(9-i for i in pat)):
                path=[q[h] for h in seq]
                s.add_clause([-g,*[e(i,j) for i,j in zip(path,path[1:])
                                   if x in (i,j)]])
        s.conf_budget(budget)
        ans=s.solve_limited(assumptions=ass)
        s.add_clause([-g])
        return ans

# Strong cheap relaxation: on K_p+Z enforce its exact clauses. For
# each single blue edge forced from a Z into K9, forbid any forward
# blue P4 on Z whose endpoints see this same vertex. Its order here
# is the cyclic order starting just after that K9 vertex.
@lru_cache(None)
def quick(p,g,template_z_h):
    hseq=template_z_h
    H=[i for i,x in enumerate(hseq) if x=='H']
    Z=[i for i,x in enumerate(hseq) if x=='Z']
    m=len(Z)
    e={ij:t for t,ij in enumerate(combinations(range(m),2),1)}
    get=lambda i,j:e[min(i,j),max(i,j)]
    forced={h:set() for h in H}
    for i,x in enumerate(Z):
        vs=sorted(H+[x])
        for seq in (pat,tuple(9-i for i in pat)):
            path=[vs[k] for k in seq]
            loc=path.index(x)
            if loc==0: forced[path[1]].add(i)
            if loc==9: forced[path[8]].add(i)
    extra=set()
    for h,adj in forced.items():
        order=sorted(range(m),key=lambda i:(Z[i]-h)%len(hseq))
        for i,j,k,l in combinations(order,4):
            if i in adj and l in adj: extra.add((-get(i,j),-get(j,k),-get(k,l)))
    with Minisat22(bootstrap_with=constraints(p,g)) as s:
        for cl in extra: s.add_clause(cl)
        return s.solve()

# A feasible small projection merely leaves a full branch OPEN. For an
# exclusion every fitting template must either fail the quick test or
# return UNSAT. An untested query or a limited exit also leaves it open.
for p in (7,6):
    for inner in (True,False):
        pq=(9,p) if inner else (p,9)
        active=set(branches[pq])-gap_ex[pq]
        buckets={}
        for pr,t in templates(p,inner):
            buckets.setdefault(pr,[]).append(t)
        cover={pr:{uv for uv in active if fits(*uv,pr)} for pr in buckets}
        compatible=set(); unresolved=set(); eliminated=set()
        hist=Counter()
        S=Projection(24)  # 2 + 9 + p + (13-p) = 24
        for pr in sorted(buckets,key=lambda x:(-len(cover[x]),len(buckets[x]))):
            relevant=cover[pr]-compatible
            if not relevant: continue
            if monotonic()>deadline:
                unresolved.update(relevant); continue
            budgetout=False
            for t in buckets[pr]:
                if monotonic()>deadline:
                    budgetout=True; break
                gg=tuple(t[:i].count('K') for i,c in enumerate(t) if c=='Z')
                hz=''.join(c for c in t if c in 'HZ')
                if not quick(p,gg,hz):
                    hist['quick UNSAT']+=1
                    continue
                ans=S.query(t,650)
                if ans is True:
                    hist['projected SAT']+=1
                    compatible.update(cover[pr])
                    break
                if ans is False: hist['projected UNSAT']+=1
                else: hist['limited exit']+=1; budgetout=True
            if budgetout: unresolved.update(relevant)
        S.s.delete()
        eliminated=active-compatible-unresolved
        print("arc counts",pq,"distinct compressed profiles",len(buckets),
              "templates",sum(map(len,buckets.values())),
              "newly excluded beyond gap-only",len(eliminated),
              "newly excluded positions",sorted(eliminated),
              "compatible with a reduced model",len(compatible),
              "unresolved",len(unresolved-compatible),"queries",dict(hist),
              "elapsed",round(monotonic()-start,2),flush=True)
        if monotonic()>deadline: break
    if monotonic()>deadline: break
```
