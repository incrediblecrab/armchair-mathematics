```python
from itertools import combinations_with_replacement, product
from functools import lru_cache
from collections import Counter

pc = int.bit_count

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def subs(m):
    s = m
    while True:
        yield s
        if not s:
            return
        s = (s-1) & m

# Each tuple gives the column-neighbor masks of the rows of one tree.
def transpose(rows, n):
    return tuple(sum(1 << i for i,v in enumerate(rows) if v >> j & 1)
                 for j in range(n))

types = {}
for name,rows,n in [('S',(15,),4), ('P',(3,6),3), ('B',(7,4),3)]:
    types[name+str(len(rows))] = rows,n
    types[name+str(n)] = transpose(rows,n),len(rows)

forests = [f for f in combinations_with_replacement(sorted(types),3)
           if sum(len(types[t][0]) for t in f)==7]
assert len(forests)==11

@lru_cache(None)
def profiles(i,j):
    ans = []
    for a,b,t,u in product(range(5),range(5),range(5),range(4)):
        # a,b: matched and unmatched low rows; t,u: corresponding low cols.
        if a+t>4 or i+j+a+b+t+u!=13:
            continue
        if a+b and j>5-b or t+u and i>4-u:
            continue
        if a+b and t+u:
            assert a+t==4 and j==5-b and i==4-u
        ans.append((a,b,t,u))
    return ans

@lru_cache(None)
def margins(gin,gout,t,u,n):
    # A square mixed block. Its selected t+u low copies avoid all highs in I.
    # Max-flow/min-cut, enumerating high-shore subsets by the two group sizes.
    P = [0]
    Q = [0]
    for g in gin: P.append(P[-1]+g)
    for g in gout: Q.append(Q[-1]+g)
    return all(P[i]+Q[j] <= t*min(3,j)+u*min(4,j)
               +(4-t)*min(3,i+j)+(n-4-u)*min(4,i+j)
               for i in range(len(P)) for j in range(len(Q)))

def margin_table(g):
    n=len(g)
    ans={}
    for mask in range(1,1<<n):
        h=tuple(sorted((g[i] for i in bits(mask)),reverse=True))
        k=tuple(sorted((g[i] for i in bits(((1<<n)-1)^mask)),reverse=True))
        ans[mask]={(t,u) for t in range(5) for u in range(n-3)
                   if margins(h,k,t,u,n)}
    return ans

def make_options(F,G,mark):
    dr=[5+(i==mark) for i in range(7)]
    dc=[5]*8
    rg=[d-pc(f) for d,f in zip(dr,F)]
    cg=[d-pc(f) for d,f in zip(dc,G)]
    mr,mc=margin_table(rg),margin_table(cg)
    edges=[(x,y) for x,f in enumerate(F) for y in bits(f)]
    eid={e:i for i,e in enumerate(edges)}
    ans=[[] for _ in edges]
    for I in range(1,128):
        union=multi=0
        for x in bits(I):
            multi |= union & F[x]
            union |= F[x]
        for y in bits(union & ~multi):
            x=(G[y]&I).bit_length()-1
            e=eid[x,y]
            for extra in subs(255^union):
                J=(1<<y)|extra
                i,j=pc(I),pc(J)
                for a,b,t,u in profiles(i,j):
                    if (a,b) not in mc[J] or (t,u) not in mr[I]:
                        continue
                    L,R=i+a+b,j+t+u
                    # A saturated high vertex sees every copy outside the
                    # opposite shore. Any other nonendpoint on its own shore
                    # has a contained neighborhood. Shared heavy edges at the
                    # dominating vertex then cannot be critical.
                    forbidden=0
                    impossible=False
                    low_conditions=[]
                    for H,w,nbr,dg,z,lm,lu,rev in (
                        (I,x,F,dr,L,a,b,False),(J,y,G,dc,R,t,u,True)):
                        for v in bits(H):
                            deg=dg[v]-(v==w)
                            if deg>z+2:
                                impossible=True
                                break
                            if deg!=z+2:
                                continue
                            others=H & ~(1<<w) & ~(1<<v)
                            for q in bits(others):
                                for c in bits(nbr[q]):
                                    assert nbr[v] >> c & 1 or impossible or deg==z+2
                                    # If this containment is incompatible with
                                    # the fixed forest then the option is impossible.
                                    if not (nbr[v]>>c&1):
                                        impossible=True
                                        break
                                    forbidden |= 1<<eid[(c,v) if rev else (v,c)]
                            if lm+lu:
                                poss=nbr[v]
                                if v==w:
                                    poss &= ~(1<<(x if rev else y))
                                em=sum(1<<eid[(c,v) if rev else (v,c)] for c in bits(poss))
                                low_conditions.append((em,3+lu))
                    if not impossible:
                        ans[e].append(((J,t,u),(I,a,b),forbidden,tuple(low_conditions)))
    return edges,ans,rg,cg

def feasible(edges,options,rg,cg,component,required):
    # Exact tree DP for this projection; mixed-block entries not yet shared
    # across different rectangles. A failure is an upper-bound certificate.
    adj=[[] for _ in range(15)]
    for e in component:
        if required>>e&1:
            x,y=edges[e]; y+=7
            adj[x].append((y,e)); adj[y].append((x,e))
    def visit(v,parent):
        n,g=(7,rg[v]) if v<7 else (8,cg[v-7])
        states={(0,0,0)}
        for w,e in adj[v]:
            if w==parent: continue
            ch=visit(w,v)
            if not ch: return set()
            avail=set()
            for rr,cc,forbid,conds in options[e]:
                if forbid&required or any(pc(mask&~required)<k for mask,k in conds):
                    continue
                here,there=(rr,cc) if v<7 else (cc,rr)
                if there not in child_ok_cache[w]:
                    m,t,u=there
                    gn=(rg[w],7) if w<7 else (cg[w-7],8)
                    child_ok_cache[w][there]=any(
                        not(m&M) and t+T<=4 and u+U<=gn[1]-4
                        and t+T+u+U<=gn[1]-gn[0] for M,T,U in ch)
                if child_ok_cache[w][there]:
                    avail.add(here)
            states={(M|m,T+t,U+u) for M,T,U in states for m,t,u in avail
                    if not M&m and T+t<=4 and U+u<=n-4 and T+t+U+u<=n-g}
            if not states: break
        return states
    seen=set()
    for v in range(15):
        if not adj[v] or v in seen: continue
        child_ok_cache=[{} for _ in range(15)]
        if not visit(v,-1): return False
        todo=[v]
        while todo:
            z=todo.pop()
            if z not in seen:
                seen.add(z); todo.extend(w for w,_ in adj[z])
    return True

for f in forests:
    F=[]; components=[]; offset=0
    for name in f:
        rows,n=types[name]; start=sum(map(pc,F))
        F.extend(v<<offset for v in rows); offset+=n
        components.append(tuple(range(start,start+4)))
    G=transpose(F,8)
    hist=Counter(); fullmarks=[]
    for mark in range(7):
        E,opts,rg,cg=make_options(F,G,mark)
        allmask=(1<<12)-1
        if all(feasible(E,opts,rg,cg,c,allmask) for c in components):
            fullmarks.append(mark)
            hist[12]+=1
            continue
        # Test all eleven-edge targets jointly across components before
        # weakening further; report the greatest surviving target size.
        for size in range(11,-1,-1):
            from itertools import combinations
            ok=False
            for missing in combinations(range(12),12-size):
                target=allmask ^ sum(1<<e for e in missing)
                if all(feasible(E,opts,rg,cg,c,target) for c in components):
                    ok=True; break
            if ok:
                hist[size]+=1
                break
    print(f, 'projected upper bounds by marked row:',dict(sorted(hist.items())),
          '12/12 surviving marks:',fullmarks,flush=True)
```
