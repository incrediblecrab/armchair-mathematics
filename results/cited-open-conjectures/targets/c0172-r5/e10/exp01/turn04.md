```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import numpy as np
from pysat.solvers import Solver

@lru_cache(None)
def disks(P,I):
    if len(P)==2:
        return ((),) if not I else ()
    u,v=P[0],P[-1]
    out=[]
    for h in range(1,len(P)-1):
        f=tuple(sorted((u,v,P[h])))
        for s in range(1<<len(I)):
            L=tuple(x for i,x in enumerate(I) if s>>i&1)
            R=tuple(x for x in I if x not in L)
            for A in disks(P[:h+1],L):
                for B in disks(P[h:],R):
                    out.append(tuple(sorted(A+B+(f,))))
    for x in I:
        f=tuple(sorted((u,v,x)))
        for A in disks(P+(x,),tuple(y for y in I if y!=x)):
            if not any(u in g and v in g for g in A):
                out.append(tuple(sorted(A+(f,))))
    return tuple(out)

def census(k,j,limit):
    sides=[]
    for r in range(1,limit+1):
        b=k+r
        for t in range(limit-r+1):
            n=b+t
            for F in disks(tuple(range(b)),tuple(range(b,n))):
                if t==2:
                    sw=lambda x: 2*b+1-x if x>=b else x
                    if F>tuple(sorted(tuple(sorted(map(sw,f))) for f in F)): continue
                E={e for f in F for e in combinations(f,2)}
                ch=sum(1<<i for i,(x,y) in enumerate(combinations(range(k),2))
                       if y!=x+1 and (x,y) in E)
                H=[h for h,f in enumerate(F) if j not in f and j+1 not in f]
                for s in range(1<<len(H)):
                    M=tuple(h for i,h in enumerate(H) if s>>i&1)
                    if any(all(v not in F[h] for h in M) for v in range(k,b)):
                        sides.append((b,n,F,M,ch))
    return sides

def indexed(keys):
    d={}
    for i,x in enumerate(keys): d[x]=d.get(x,0)|(1<<i)
    return d

def profiles(k,j,A,ts):
    pc=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)
    sat=np.array([15 if x.bit_count()>=3 else x for x in range(16)],dtype=np.uint32)
    tables=[[] for p in ts]
    prev=None
    for b,n,F,M,ch in A:
        if F!=prev:
            q=list(product(range(4),repeat=n-k))
            colors=np.array([p+y for p in ts for y in q],dtype=np.uint8)
            colbits=1<<colors
            N=[sorted({w for f in F if v in f for w in f if v!=w}) for v in range(n)]
            nm=np.column_stack([np.bitwise_or.reduce(colbits[:,s],axis=1) for s in N])
            fm=np.column_stack([np.bitwise_or.reduce(colbits[:,f],axis=1) for f in F])
            prev=F
        ok=np.ones(colors.shape[0],dtype=bool)
        masks=nm.copy()
        for h in M:
            ok &= pc[fm[:,h]]==3
            for v in F[h]:
                masks[:,v] |= 15^fm[:,h]
        for v in range(k,n):
            d=len(N[v])+sum(v in F[h] for h in M)
            ok &= pc[masks[:,v]]>=min(3,d)
        row=np.zeros(len(colors),dtype=np.uint32)
        for v in range(k): row |= sat[masks[:,v]]<<(4*v)
        rows=row.reshape(len(ts),-1)
        valid=ok.reshape(len(ts),-1)
        for z,T in enumerate(tables):
            raw=set(map(int,rows[z,valid[z]]))
            top=[]
            for x in sorted(raw,key=int.bit_count,reverse=True):
                if not any((x|y)==y for y in top): top.append(x)
            T.append(tuple(sorted(top)))
    return tables

def join_types(k,j,T):
    types=indexed(T)
    rows=sorted({x for t in types for x in t})
    ii={x:1<<i for i,x in enumerate(rows)}
    own={t:sum(ii[x] for x in t) for t in types}
    allow=[]
    for v in range(k):
        masks=indexed([(x>>(4*v))&15 for x in rows])
        allow.append([sum(ids for b,ids in masks.items() if (a|b).bit_count()>=3)
                      for a in range(16)])
    neighbors={}
    for x in rows:
        L=[allow[v][(x>>(4*v))&15] for v in range(k)]
        base=(1<<len(rows))-1
        for v in range(k):
            if v not in (j,j+1): base &= L[v]
        first=base&L[j]; second=base&L[j+1]
        neighbors[x]=(base,first,second,first&second)
    d={}
    for t in types:
        base=first=second=full=0
        for x in t:
            b,l,r,f=neighbors[x]
            base|=b; first|=l; second|=r; full|=f
        eligible=gap=good=0
        for u,ids in types.items():
            w=own[u]
            if base&w: eligible |= ids
            if full&w: good |= ids
            elif first&w and second&w: gap |= ids
        d[t]=(eligible,gap,good)
    return d

def direct(k,j,A,B,ts):
    faces=[]
    fresh=k
    for b,n,F,M,_ in (A,B):
        loc=list(range(k))+list(range(fresh,fresh+n-k)); fresh+=n-k
        for h,f in enumerate(F):
            x,y,z=[loc[v] for v in f]
            if h in M:
                faces.extend(((x,y,fresh),(y,z,fresh),(z,x,fresh))); fresh+=1
            else:
                faces.append((x,y,z))
    N=[set() for _ in range(fresh)]
    for f in faces:
        for x,y in combinations(f,2):
            N[x].add(y); N[y].add(x)
    V=lambda v,c: 1+4*v+c
    flags={j:4*fresh+1,j+1:4*fresh+2}
    with Solver(name='g3') as sol:
        for v,s in enumerate(N):
            sol.add_clause([V(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):
                sol.add_clause([-V(v,a),-V(v,b)])
            for S in combinations(range(4),min(3,len(s))-1):
                sol.add_clause(([-flags[v]] if v in flags else [])+
                               [V(w,c) for w in s for c in range(4) if c not in S])
        def solve(p,skip=()):
            assumptions=[V(i,c) for i,c in enumerate(p)]
            assumptions += [(-f if v in skip else f) for v,f in flags.items()]
            if not sol.solve(assumptions=assumptions): return None
            m=set(sol.get_model())
            a=tuple(next(c for c in range(4) if V(v,c) in m) for v in range(fresh))
            assert all(len({a[w] for w in s})>=min(3,len(s)) for v,s in enumerate(N)
                       if v not in skip)
            return ''.join(map(str,a))
        good=[]; gap=[]
        for p in ts:
            tag=''.join(map(str,p))
            c=solve(p)
            if c is not None: good.append((tag,c)); continue
            left=solve(p,(j+1,)); right=solve(p,(j,))
            if left is not None and right is not None: gap.append((tag,left,right))
        return good,gap

def run(k,j,limit):
    A=census(k,j,limit); m=len(A); C=[s[-1] for s in A]
    by=indexed(C); legal={c:sum(ids for h,ids in by.items() if not h&c) for c in by}
    L=[legal[c] for c in C]
    # The two exterior rim neighbors at an endpoint are distinct. At an
    # internal vertex, two degree-2 sides would repeat the same seam chord.
    # Thus every legal gluing has actual seam demands all equal to 3.
    ts=[p for p in product(range(4),repeat=k) if p[0]==0
        and all(p[i]<=1+max(p[:i]) for i in range(1,k))]
    tables=profiles(k,j,A,ts)
    wins=np.zeros((m,m),dtype=np.uint16)
    gap_union=[0]*m
    gap_trace_counts={}
    total=Counter()
    for p,T in zip(ts,tables):
        D=join_types(k,j,T)
        cnt=Counter()
        for i,(t,l) in enumerate(zip(T,L)):
            base,gap,good=D[t]
            base &= l; gap &= l; good &= l
            cnt['others_ok']+=base.bit_count()
            cnt['conditional_joint_gap']+=gap.bit_count()
            cnt['all_ok']+=good.bit_count()
            gap_union[i] |= gap
            wins[i] += np.unpackbits(np.frombuffer(good.to_bytes((m+7)//8,'little'),
                                                   dtype=np.uint8),bitorder="little",count=m)
        if cnt['conditional_joint_gap']:
            gap_trace_counts[''.join(map(str,p))]=cnt['conditional_joint_gap']
        total.update(cnt)
    simple=sum(l.bit_count() for l in L)
    hist=Counter(dict(zip(*[map(int,x) for x in np.unique(wins[wins>0],return_counts=True)])))
    assert sum(hist.values())==simple
    print("CENSUS k,j,off",k,j,limit,"sides/simple ordered pairs",m,simple,
          "normalized trace-pair totals",dict(total),flush=True)
    print("number of successful canonical traces per pair -> ordered pair count:",
          dict(sorted(hist.items())),flush=True)
    print("ordered pairs with conditional joint conflict on some trace:",
          sum(x.bit_count() for x in gap_union),"gap trace counts:",gap_trace_counts,flush=True)
    best=None
    for i,mask in enumerate(gap_union):
        mask &= ~((1<<i)-1)
        while mask:
            bit=mask&-mask; h=bit.bit_length()-1; mask-=bit
            # Prefer examples with actual marks on both sides and few escape traces.
            key=(not(A[i][3] and A[h][3]),int(wins[i,h]),
                 A[i][1]+A[h][1]-k+len(A[i][3])+len(A[h][3]),i,h)
            if best is None or key<best: best=key
    if best is not None:
        i,h=best[-2:]
        full,gap=direct(k,j,A[i],A[h],ts)
        assert len(full)==wins[i,h] and gap
        print("EXAMPLE (b,n,faces,0-based marks), identify equal seam indices:",
              A[i][:-1],A[h][:-1],flush=True)
        print("direct SAT #full traces, #conditional gap traces:",len(full),len(gap),
              "one full (trace,coloring):",full[0],
              "one gap (trace,coloring when dropping j+1,coloring when dropping j):",gap[0],
              flush=True)

run(4,1,3)
run(5,1,2)
```
