```python
import itertools as it
import time
from functools import lru_cache
from pysat.solvers import Solver

def certify(n,k,limit):
    start=time.monotonic()
    N=n+2; M=2*k+1; g=M+2
    E=sorted({tuple(sorted((i,(i+1)%n))) for i in range(n)} |
             {(i,h) for i in range(n) for h in (n,n+1)})
    ix={e:i for i,e in enumerate(E)}
    def edge(a,b): return ix[tuple(sorted((a,b)))]
    cuts=[tuple(((s>>a)^(s>>b))&1 for a,b in E) for s in range(1<<(N-1))]
    clauses=[]; ids=it.count(1)
    X=[tuple(next(ids) for _ in range(k)) for _ in E]
    for x in X: clauses.extend([-b,a] for a,b in zip(x,x[1:]))
    blockers=[[-x[0] if d else x[-1] for x,d in zip(X,c)] for c in cuts]

    @lru_cache(None)
    def digit(ts,h):
        assert 1<=h<=len(ts)*k
        if len(ts)==1:
            t=ts[0]
            return X[t-1][h-1] if t>0 else -X[-t-1][k-h]
        if ts[0]<0: return -digit(tuple(-t for t in ts),len(ts)*k+1-h)
        i=len(ts)//2
        a,b=ts[:i],ts[i:]; A,B=k*len(a),k*len(b)
        z=next(ids)
        for j in range(max(0,h-B),min(A,h)+1):
            clauses.append(([-digit(a,j)] if j else [])+
                           ([-digit(b,h-j)] if h-j else [])+[z])
        for j in range(max(0,h-1-B),min(A,h-1)+1):
            q=h-1-j
            clauses.append(([digit(a,j+1)] if j<A else [])+
                           ([digit(b,q+1)] if q<B else [])+[-z])
        return z

    for l in range(3,N+1):
        for v in it.combinations(range(N),l):
            es=[j for j,(a,b) in enumerate(E) if a in v and b in v]
            if len(es)!=l or not all(sum(a in E[j] for j in es)==2 for a in v): continue
            reach={v[0]}
            for _ in v:
                for j in es:
                    if reach.intersection(E[j]): reach.update(E[j])
            if len(reach)!=l: continue
            local=[sum(c[e]<<i for i,e in enumerate(es)) for c in cuts]
            for f in range(1<<l):
                w=f.bit_count()
                if not w%2: continue
                ts=tuple(-(e+1) if f>>i&1 else e+1 for i,e in enumerate(es))
                H=k-l+(w+3)//2
                if H>0: clauses.append([digit(ts,H)])
                for cf,B in zip(local,blockers):
                    loss=(cf^f).bit_count()-1
                    if loss and H+loss>0: B.append(-digit(ts,H+loss))
    clauses.extend(blockers)
    for pi in it.permutations(range(N)):
        ep=[tuple(sorted((pi[a],pi[b]))) for a,b in E]
        if not all(e in ix for e in ep): continue
        guard=[]
        for i,e in enumerate(ep):
            j=ix[e]
            if j==i: continue
            x,y=X[i],X[j]
            clauses.extend(guard+[-a,b] for a,b in zip(x,y))
            z=next(ids)
            for s in range(k+1):
                clauses.append(guard+([-x[s-1]] if s else [])+
                               ([y[s]] if s<k else [])+[z])
            guard=[-z]

    # Integer terminal coloring. All possible pairs of hub colors, modulo
    # palette permutations, are represented by their intersection size.
    colors=[a for a in range(1<<M) if a.bit_count()==k]
    ci={a:i for i,a in enumerate(colors)}
    compatible=[[0]*len(colors) for _ in range(k+2)]
    for i,a in enumerate(colors):
        for j,b in enumerate(colors):
            d=k-(a&b).bit_count()
            for p in (d,d+1):
                if 1<=p<=k+1: compatible[p][i]|=1<<j
    hubA=ci[(1<<k)-1]
    rim=[edge(i,(i+1)%n) for i in range(n)]
    def coloring(p):
        for r in sorted(range(k+1),key=lambda v:abs(2*v-k)):
            hubB=ci[((1<<r)-1)|(((1<<(k-r))-1)<<k)]
            dom=[compatible[p[edge(i,n)]][hubA]&compatible[p[edge(i,n+1)]][hubB]
                 for i in range(n)]
            def dfs(dom,left):
                if not left: return [d.bit_length()-1 for d in dom]
                i=min(left,key=lambda j:dom[j].bit_count())
                pool=dom[i]
                while pool:
                    bit=pool&-pool; pool^=bit; c=bit.bit_length()-1
                    tmp=dom.copy(); tmp[i]=bit
                    for j,e in (((i-1)%n,rim[(i-1)%n]),((i+1)%n,rim[i])):
                        tmp[j]&=compatible[p[e]][c]
                    if all(tmp):
                        result=dfs(tmp,left-{i})
                        if result is not None: return result
                return None
            if all(dom):
                a=dfs(dom,set(range(n)))
                if a is not None: return [colors[j] for j in a+[hubA,hubB]]
        return None

    @lru_cache(None)
    def path(a,b,L):
        if L==0: return (a,) if a==b else None
        for c in colors:
            if a&c: continue
            ans=path(c,b,L-1)
            if ans is not None: return (a,)+ans
        return None

    count=fail=0
    with Solver(name="cadical195",bootstrap_with=clauses) as S:
        while time.monotonic()-start<limit:
            S.conf_budget(3000)
            ok=S.solve_limited()
            if ok is None: continue
            if not ok:
                print("EXHAUSTED rim,k",n,k,"unscaled verified",count-fail,
                      "unscaled failures",fail,"seconds",round(time.monotonic()-start,2),flush=True)
                return
            model=S.get_model()
            p=tuple(1+sum(model[z-1]>0 for z in x) for x in X)
            a=coloring(p)
            if a is None:
                fail+=1
                if fail<=2: print("no unscaled coloring",n,k,p,flush=True)
            else:
                vertices=N; edges=0
                for (u,v),pe in zip(E,p):
                    for L in (2*pe,g-2*pe):
                        walk=path(a[u],a[v],L)
                        assert walk and len(walk)==L+1 and walk[0]==a[u] and walk[-1]==a[v]
                        assert all(not (x&y) for x,y in zip(walk,walk[1:]))
                        vertices+=L-1; edges+=L
                assert vertices==N+len(E)*(g-2) and edges==g*len(E)
                if count==fail:
                    print("expanded certificate example",n,k,"p",p,"vertex color masks",a,
                          "order",vertices,"size",edges,flush=True)
            count+=1
            clause=[]
            for x,v in zip(X,p):
                if v>1: clause.append(-x[v-2])
                if v<=k: clause.append(x[v-1])
            S.add_clause(clause)
    print("PARTIAL",n,k,count,fail,flush=True)

for n,k,limit in [(4,4,20),(5,5,40),(5,4,215)]:
    certify(n,k,limit)
```
