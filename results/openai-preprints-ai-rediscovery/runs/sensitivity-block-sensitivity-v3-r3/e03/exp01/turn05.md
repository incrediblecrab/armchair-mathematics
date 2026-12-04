```python
from itertools import combinations_with_replacement
from collections import Counter
from time import monotonic
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# No symmetry assumption on the coloring. Average over embeddings of
# each marked face. Condition each sensitivity cap on the colors of
# BOTH endpoints of a marked incident edge. Every additional neighbor
# and that edge belong to a common square, whose 16-state distribution
# must agree with the distributions on all its retained edges.
def square_lp(m, w, support, radius, seconds):
    V = {(0,)*m}
    for k in range(1, min(m,support)+1):
        for t in combinations_with_replacement(range(1,w+1), k):
            if sum(t) <= radius or k == 1:
                V.add((0,)*(m-k)+t)
    vs = sorted(V)
    bounds = []
    def alloc(n):
        i = len(bounds)
        bounds.extend([(0,1)]*n)
        return i
    p = {v:alloc(1) for v in vs}
    for v in vs:
        if sum(a != 0 for a in v) <= 1:
            bounds[p[v]] = (int(sum(v)==w),)*2
    R,C,A,b = [[],[]],[[],[]],[[],[]],[[],[]]
    def add(eq, terms, rhs):
        t = int(eq)
        r = len(b[t])
        for j,h in terms:
            R[t].append(r); C[t].append(j); A[t].append(h)
        b[t].append(rhs)
    E,Q = {},{}
    def edge(v,a):
        # v = lower orbit, a = lower weight of the marked row.
        key = (v,a)
        if key not in E:
            u = list(v); u[u.index(a)] += 1
            u = tuple(sorted(u))
            e = E[key] = alloc(4)
            add(1,[(e+h,1) for h in range(4)],1)
            add(1,[(e+1,1),(e+3,1),(p[v],-1)],0)
            add(1,[(e+2,1),(e+3,1),(p[u],-1)],0)
        return E[key]
    def square(rest,lo):
        # lo has one entry for two marked bits of a common row, or
        # two entries for bits in distinct rows, in canonical order.
        key = (rest,lo)
        if key in Q: return Q[key]
        q = Q[key] = alloc(16)
        add(1,[(q+h,1) for h in range(16)],1)
        def weights(c):
            x,y = c&1,c>>1
            return (lo[0]+x+y,) if len(lo)==1 else (lo[0]+x,lo[1]+y)
        corners = [tuple(sorted(rest+weights(c))) for c in range(4)]
        for c,h in [(0,1),(0,2),(1,2),(2,1)]:
            if corners[c] not in V or corners[c+h] not in V: continue
            a = weights(c)[0 if h==1 or len(lo)==1 else 1]
            e = edge(corners[c],a)
            for s in range(4):
                terms = [(q+z,1) for z in range(16)
                         if ((z>>c)&1) + 2*((z>>(c+h))&1) == s]
                add(1,terms+[(e+s,-1)],0)
        if len(lo)==1 or lo[0]==lo[1]:
            for z in range(16):
                if z&2 and not z&4:
                    add(1,[(q+z,1),(q+(z^6),-1)],0)
        return q

    for v in vs:
        dirs = []
        for j,a in enumerate(v):
            for bit,num in [(0,w-a),(1,a)]:
                if num==0: continue
                u = list(v); u[j] += 1-2*bit
                u = tuple(sorted(u))
                if u in V:
                    dirs.append((j,bit,num,edge(u if bit else v,a-bit)))
        seen = set()
        for i,x,_,e in dirs:
            if (v[i],x) in seen: continue
            seen.add((v[i],x))
            hits = Counter()
            for j,y,num,_ in dirs:
                d = num-int(i==j and x==y)
                if d==0: continue
                rest = tuple(v[k] for k in range(m) if k!=i and k!=j)
                a,bb = v[i]-x,v[j]-y
                if i==j:
                    lo,c,h = (v[i]-x-y,),x+2*y,1
                elif a<=bb:
                    lo,c,h = (a,bb),x+2*y,1
                else:
                    lo,c,h = (bb,a),y+2*x,2
                hits[(square(rest,lo),c,h)] += d
            for color in (0,1):
                for other in (0,1):
                    s = (other+2*color) if x else (color+2*other)
                    terms = [(e+s, int(color!=other)-(6 if color else 2))]
                    for (q,c,h),d in hits.items():
                        for z in range(16):
                            if ((z>>c)&1)==color and ((z>>(c^h))&1)==other and ((z>>(c^(3^h)))&1)!=color:
                                terms.append((q+z,d))
                    add(0,terms,0)

    M = [coo_matrix((A[t],(R[t],C[t])),shape=(len(b[t]),len(bounds))).tocsr()
         for t in (0,1)]
    res = linprog([0]*len(bounds),A_ub=M[0],b_ub=b[0],A_eq=M[1],b_eq=b[1],
                  bounds=bounds,method='highs',options={'time_limit':seconds})
    return res.status,(len(V),len(E),len(Q)),len(bounds)

start = monotonic()
excluded = set()
for support,extra,limit in [(3,2,9),(4,3,14),(5,4,19)]:
    for w in range(2,7):
        if w in excluded or monotonic()-start > 235: continue
        ans,orbits,n = square_lp(13,w,support,w+extra,limit)
        print("width",w,"support",support,"radius",w+extra,
              "vertex/edge/square orbits",orbits,"variables",n,
              "LP status",ans,"(0 feasible, 1 timeout, 2 infeasible)",flush=True)
        if ans==2: excluded.add(w)
```
