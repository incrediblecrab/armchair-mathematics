```python
import itertools, math
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

# Scale t,x,y by n. The tetrahedron is 0<=t<=n, 0<=x<=n-t, 0<=y<=t.
# A mask pixel for slope (a,b) tests floor(x-a*t), floor(y-b*t).
def model(n, axes):
    events = {F(0), F(n, 2), F(n)}
    for speeds in ([-1, 0] + [v[0] for v in axes],
                   [0, 1] + [v[1] for v in axes]):
        for a,b in itertools.combinations(speeds,2):
            d = abs(F(a)-b)
            if d:
                events.update(F(k)/d for k in range(1,math.ceil(n*d)))
    events = sorted(events)
    keys, kinds, weights, rows, cols = {}, [], [], [], []
    def var(key, kind, weight):
        if key not in keys:
            keys[key] = len(keys)
            kinds.append(kind)
            weights.append(weight)
        return keys[key]
    def cuts(t, end, speeds):
        out = {F(0), end}
        for v in speeds:
            off = v*t
            out.update(off+i for i in range(math.floor(-off)+1, math.ceil(end-off)))
        return sorted(out)
    for k,(lo,hi) in enumerate(zip(events,events[1:])):
        t = (lo+hi)/2
        xs = cuts(t,n-t,[v[0] for v in axes])
        ys = cuts(t,t,[v[1] for v in axes])
        cv = [var(('x',k,i),0,(r-l)*(hi-lo)) for i,(l,r) in enumerate(zip(xs,xs[1:]))]
        rv = [var(('y',k,j),0,(r-l)*(hi-lo)) for j,(l,r) in enumerate(zip(ys,ys[1:]))]
        for i,(l,r) in enumerate(zip(xs,xs[1:])):
            x = (l+r)/2
            for j,(d,u) in enumerate(zip(ys,ys[1:])):
                y = (d+u)/2
                vs = [cv[i],rv[j]]
                for s,(a,b) in enumerate(axes,1):
                    vs.append(var((s,math.floor(x-a*t),math.floor(y-b*t)),s,F(1)))
                rows.extend([len(rows)//4]*4)
                cols.extend(vs)
    mat = coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(rows)//4,len(keys))).tocsr()
    return mat,np.array(kinds),weights

# Opposite edges have length one. Their scalar product is g; C, the
# midpoint displacement, is perpendicular to both. The diameter is one.
def prices(axes,g):
    c2 = (1-abs(g))/2
    ans = []
    certs = []
    for a,b in axes:
        p,q = float(a)+.5,float(b)-.5
        v2 = c2+p*p+q*q+2*g*p*q
        ans.append(1/math.sqrt(v2))
        certs.append({(i,j) for i in [-1,1] for j in [-1,1]
                      if (1+i*p+j*q)**2 >= v2-1e-12})
    return None if certs[0]&certs[1] else np.array([1.,*ans])

def run(n, dirs, g):
    axes = [(F(p,2)-F(1,2),F(q,2)+F(1,2)) for p,q in dirs]
    price = prices(axes,g)
    if price is None:
        print("common certificate",dirs,g)
        return
    M,k,w = model(n,axes)
    cost = np.array(list(map(float,w)))*price[k]
    rhs = np.ones(M.shape[0])
    base = n*n/4
    # Discount threshold: at beta=1 the actual oblique prices are used.
    # An LP equality even at beta<1 rules out any represented improvement
    # numerically with a margin on the oblique expenditure.
    for beta in [1.,.85,.65,.45]:
        c = cost*np.where(k==0,1.,beta)
        lp = linprog(c,A_ub=-M,b_ub=-rhs,bounds=(0,1),method="highs")
        if lp.fun < base-1e-8:
            ip = milp(c,integrality=np.ones(len(c)),bounds=Bounds(0,1),
                      constraints=LinearConstraint(M,1,np.inf),
                      options={'time_limit':6.,'mip_rel_gap':1e-7})
            val = None if ip.x is None else round(float(c@np.rint(ip.x))/base,8)
            print("n,2(p,q),g,shape,beta,LP/base,IP/base,status:",
                  n,dirs,g,M.shape,beta,round(lp.fun/base,8),val,ip.status)
            break
    else:
        print("LP equals edge baseline through beta=.45:",n,dirs,g,M.shape)

for dirs in [((2,0),(-2,0)),((2,1),(-2,1)),((2,1),(-2,-1)),
             ((3,1),(-1,-3)),((3,1),(-3,-1)),((3,3),(-3,-3)),
             ((3,1),(-3,2)),((4,2),(-3,-1))]:
    for g in [0.,.75]:
        run(4,dirs,g)
```
