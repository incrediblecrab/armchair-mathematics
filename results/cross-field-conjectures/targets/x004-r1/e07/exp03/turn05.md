```python
from collections import Counter, deque
from functools import lru_cache
from itertools import accumulate, product
from operator import or_

orders = {
    5: [(3,1,2,4,0),(3,2,0,4,1),(1,3,2,4,0),(3,1,0,4,2)],
    6: [(3,5,2,1,0,4),(5,1,3,2,0,4),(5,2,3,1,0,4),(1,5,3,2,0,4)]
}

def ins(r,x,h):
    return r[:h]+(x,)+r[h:]

def sw(p,i,j):
    r = p[i]
    w = r[:j]+(r[j+1],r[j])+r[j+2:]
    return (p[0],w) if i else (w,p[1])

# Matched negative control: align the bridge items in agent 2's truth.
# Compare the two constructions with the same restriction on graph edges:
# all cuts except the cut between positions k+1 and k+2. Also count every
# retained edge that could be the FIRST crossing of this positional boundary.
def internal(k,T):
    m = 2*k+2
    T = tuple(tuple(1<<g for g in r) for r in T)
    top = [tuple(accumulate(r,or_))[:-1] for r in T]
    def rr(p):
        seen = own = a = b = 0
        r,s = p
        for t in range(m//2):
            while seen&r[a]:
                a += 1
            g = r[a]
            own |= g
            seen |= g
            a += 1
            while seen&s[b]:
                b += 1
            seen |= s[b]
            b += 1
        return own
    @lru_cache(None)
    def keep(i,g,l):
        return any((g&h).bit_count()>(l&h).bit_count() for h in top[i])
    states = [T]
    ids = {T:0}
    incoming = [0]
    adj = []
    cross = edges = 0
    for p in states:
        v = rr(p)
        out = []
        for i,j in product(range(2),range(m-1)):
            q = sw(p,i,j)
            w = rr(q)
            if w==v:
                continue
            g,l = w&~v,v&~w
            if i:
                g,l = l,g
            if not keep(i,g,l):
                continue
            if j==k:
                cross += 1
                continue
            u = ids.get(q)
            if u is None:
                assert len(states)<8192
                u = ids[q] = len(states)
                states.append(q)
                incoming.append(0)
            out.append(u)
            incoming[u] += 1
            edges += 1
        adj.append(out)
    stack = deque(i for i,d in enumerate(incoming) if not d)
    depth = [0]*len(states)
    n = 0
    while stack:
        u = stack.popleft()
        n += 1
        for v in adj[u]:
            depth[v] = max(depth[v],depth[u]+1)
            incoming[v] -= 1
            if not incoming[v]:
                stack.append(v)
    assert n==len(states)
    return n,edges,max(depth),cross

for k,chosen in orders.items():
    A,B = tuple(range(k)),tuple(range(k,2*k))
    x,y = 2*k,2*k+1
    for crossed in (False,True):
        z = Counter()
        for a,b in product(chosen,repeat=2):
            for i,j,h,l in product((1,k-1),repeat=4):
                t1 = ins(A,x,i)+ins(B,y,j)
                t2 = ins(a,y if crossed else x,h)+ins(tuple(k+g for g in b),x if crossed else y,l)
                n,e,d,c = internal(k,(t1,t2))
                z.update(truths=1,vertices=n,edges=e,first_cross_edges=c,truths_allowing_cross=bool(c))
                z["max_depth"] = max(z["max_depth"],d)
                z["max_vertices"] = max(z["max_vertices"],n)
        print("m",2*k+2,"crossed" if crossed else "aligned control",
              "internal-cut graphs",dict(z),flush=True)

# Print the decisive menus for the pure-core feedback witness in ordinary
# integer utilities. Append the newly best cut to demonstrate eligibility.
T = ((0,1,2,3,4,12,5,6,13,7,8,9,10,11),
     (3,5,2,1,0,13,4,9,12,11,8,7,6,10))
m = 14
values = [{g:13-h+(7 if i==0 and h<2 else 0) for h,g in enumerate(r)}
          for i,r in enumerate(T)]
moves = [(2,2),(1,2),(2,1),(1,1),(2,3),(1,2),(2,2),(2,10),(1,3)]
def picks(p):
    seq = []
    for t in range(m):
        seq.append(next(g for g in p[t%2] if g not in seq))
    return seq
def utility(p,i):
    return sum(values[i][g] for g in picks(p)[i::2])
def menu(p,i):
    return [utility(p,i)]+[utility(sw(p,i,j),i) for j in range(m-1)]
def suffix(p):
    seq = picks(p)
    start = max(t for t,g in enumerate(seq) if not 6<=g<12)+1
    return (start+1,seq[start:])
p = T
visited = {p}
for step,(agent,cut) in enumerate(moves,1):
    i,j = agent-1,cut-1
    q = sw(p,i,j)
    a = menu(p,i)
    assert a[cut]==max(a) and a[cut]>a[0] and q not in visited
    visited.add(q)
    print("step",step,"agent/cut",(agent,cut),"items",p[i][j:j+2],
          "stay/best",(a[0],a[cut]),"B-only suffix before/after",suffix(p),suffix(q))
    if step==8:
        print("agent 1 menus [stay, cuts 1..13] before/after step 8",menu(p,0),menu(q,0))
    p = q
```
