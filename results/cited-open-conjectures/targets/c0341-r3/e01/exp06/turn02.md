```python
from collections import Counter, deque
from fractions import Fraction as Q
from math import lcm
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Continue with exactly the graph incidence convention of run 1.
# Cut at the two spoke endpoints instead of the four adjacent ladder ends:
# their 4 masks determine which of the 16 ladder-end masks are allowed.
def sweep(s, extra):
    m, t = 3*s, (9*s-1)//2
    h = t+extra
    L = [t-3, t-3, t-2]
    adj = {}
    def edge(a,b):
        adj.setdefault(a,[]).append(b)
        adj.setdefault(b,[]).append(a)
    for i in range(m):
        d, ni = L[i%3], (i+1)%m
        for j in range(d):
            edge(('S',i,j), ('S',i,j+1))
        for j in range(h+1):
            edge(('R',i,j,0), ('R',i,j,1))
            if j:
                for b in (0,1):
                    edge(('R',i,j-1,b), ('R',i,j,b))
        for e in (0,1):
            edge(('S',i,e*d), ('R',i,e*h,0))
            edge(('R',i,e*h,1), ('S',ni,e*L[ni%3]))
    def oddwalk(start):
        dist = {(start,0):0}
        queue = deque([(start,0)])
        while queue:
            u,p = queue.popleft()
            for v in adj[u]:
                a = (v,1-p)
                if a not in dist:
                    dist[a] = dist[u,p]+1
                    if a == (start,1):
                        return dist[a]
                    queue.append(a)
    # Removing all spoke endpoints leaves only bipartite components.
    # Rotation by 3 and top-bottom reflection cover these possible roots.
    g = min(oddwalk(('S',i,0)) for i in range(3))
    assert g == 2*t+1, (s,h,g)
    def orbit(v):
        i,j = v[1]%3,v[2]
        if v[0] == 'S':
            return ('S',min(i,(1-i)%3),min(j,L[i]-j))
        b = v[3]
        return ('R',*min((i,b),((-i)%3,1-b)),min(j,h-j))
    sizes = Counter(map(orbit,adj))
    keys = sorted(sizes)
    index = {x:i for i,x in enumerate(keys)}
    def w(*v): return index[orbit(v)]
    nw = len(keys)
    # Exact max-plus circuit. Epigraph inequalities give a compact LP
    # for maximizing total orbit weight subject to MWIS <= 1.
    ops = []
    neg = -1
    def mx(options):
        opts = tuple(dict.fromkeys(tuple(x) for x in options if neg not in x))
        if not opts: return neg
        if len(opts)==1 and len(opts[0])==1: return opts[0][0]
        z = nw+len(ops)
        ops.append(opts)
        return z
    zero = mx([()])
    def strip(cost):
        states = range(len(cost[0]))
        D = {}
        for a in states:
            prev = [cost[0][a] if u==a else neg for u in states]
            for row in cost[1:]:
                prev = [mx([(prev[u],row[v]) for u in states if not u&v])
                        for v in states]
            for b in states: D[a,b] = prev[b]
        return D
    M = []
    for i,d in enumerate(L):
        P = strip([[zero,w('S',i,j)] for j in range(d+1)])
        R = strip([[zero,w('R',i,j,0),w('R',i,j,1)] for j in range(h+1)])
        mat = []
        for p in range(4):
            row = []
            for q in range(4):
                top = (p&1) | ((q&1)<<1)
                bot = (p>>1) | ((q>>1)<<1)
                row.append(mx([(P[p&1,p>>1],R[a,b]) for a in range(3)
                               for b in range(3) if not (a&top or b&bot)]))
            mat.append(row)
        M.append(mat)
    def mult(A,B):
        return [[mx([(A[i][j],B[j][k]) for j in range(4)])
                 for k in range(4)] for i in range(4)]
    B = mult(mult(M[0],M[1]),M[2])
    power, J = s, None
    while power:
        if power&1: J = B if J is None else mult(J,B)
        power //= 2
        if power: B = mult(B,B)
    root = mx([(J[p][p],) for p in range(4)])
    objective = [sizes[k] for k in keys]+[0]*len(ops)
    ri,ci,av,rhs = [],[],[],[]
    def inequality(pairs, b):
        j = len(rhs)
        for col,val in pairs:
            ri.append(j); ci.append(col); av.append(val)
        rhs.append(b)
    for j,opts in enumerate(ops,nw):
        for o in opts:
            inequality([(u,1) for u in o]+[(j,-1)],0)
    inequality([(root,1)],1)
    A = coo_matrix((av,(ri,ci)),shape=(len(rhs),len(objective))).tocsr()
    res = linprog(-np.array(objective),A_ub=A,b_ub=rhs,bounds=(0,None),
                  method='highs',options={'time_limit':30})
    if not res.success:
        print("LP unresolved",s,t,h,res.message,flush=True)
        return
    ww = [Q(float(max(0,z))).limit_denominator(10**6) for z in res.x[:nw]]
    D = lcm(*(x.denominator for x in ww))
    iw = [int(x*D) for x in ww]
    values = iw.copy()
    for opts in ops:
        values.append(max(sum(values[x] for x in o) for o in opts))
    alpha = values[root]
    total = sum(v*sizes[k] for v,k in zip(iw,keys))
    lower = Q(total,alpha)
    if (t-1)*total > (2*t-1)*alpha:
        print("STRICT",s,t,h,g,"W",total,"A",alpha,list(zip(keys,iw)),flush=True)
        return
    # Rational LP upper certificate. If rational reconstruction isn't
    # exact, charge all positive dual residuals using valid node bounds:
    # under MWIS<=1 every single weight<=1, hence bounds obtained by
    # evaluating the same circuit at the all-ones vector are valid.
    ub = [1]*nw
    for opts in ops:
        ub.append(max(sum(ub[u] for u in o) for o in opts))
    y = [Q(float(max(0,-v))).limit_denominator(10**6)
         for v in res.ineqlin.marginals]
    r = objective.copy()
    for i,j,z in zip(ri,ci,av):
        if y[i]: r[j] -= z*y[i]
    upper = y[-1]+sum(v*b for v,b in zip(r,ub) if v>0)
    assert lower <= upper
    bound = Q(2*t-1,t-1)
    print("s,t,h,n,g =",s,t,h,len(adj),g,
          "chi_f" if lower==upper else "certified interval",
          str(lower) if lower==upper else (str(lower),str(upper)),
          "bound",str(bound),"ruled out",upper<=bound,flush=True)

for s in (1,3,5,7,9):
    for extra in (1,2):
        sweep(s,extra)
```
