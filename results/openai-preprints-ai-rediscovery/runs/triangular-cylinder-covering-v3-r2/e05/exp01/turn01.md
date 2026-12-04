```python
import itertools as it
import math
import time
from fractions import Fraction as F
from collections import defaultdict
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint, minimize
from scipy.sparse import coo_matrix

# alcove coordinates: v0=000,v1=100,v2=110,v3=111; the half-cover seam is y=n/2.
V = np.array([[0,0,0],[1,0,0],[1,1,0],[1,1,1]], dtype=int)
pairs = list(it.combinations(range(4),2))
def primitive(a):
    a = a // np.gcd.reduce(abs(a))
    return a if next(x for x in a if x) > 0 else -a
D = np.array([primitive(V[j]-V[i]) for i,j in pairs] +
             [primitive(2*(V[0]+V[j])-V.sum(axis=0)) for j in [1,2,3]] +
             [primitive(4*v-V.sum(axis=0)) for v in V])
W = np.array([[-x,x-y,y-z,z] for x,y,z in D])
tau = np.maximum(0,W).sum(axis=1)
# h_ij is an edge length squared, normalized so the diameter is one.
Q = np.array([-W[:,i]*W[:,j] for i,j in pairs]).T
regular = np.ones(6)

def cells(n):
    ans = []
    for p in it.product(range(n),repeat=3):
        for perm in it.permutations(range(3)):
            v = np.tile(p,(4,1))
            for j,k in enumerate(perm):
                v[j+1:,k] += 1
            if np.all(v[:,0]>=v[:,1]) and np.all(v[:,1]>=v[:,2]):
                ans.append(v)
    assert len(ans)==n**3
    return np.array(ans)

def hull(points):
    ps = sorted(set(points))
    def half(seq):
        h = []
        for x,y in seq:
            while len(h)>=2:
                (a,b),(c,d) = h[-2:]
                if (c-a)*(y-b) > (d-b)*(x-a): break
                h.pop()
            h.append((x,y))
        return h[:-1]
    return tuple(half(ps)+half(reversed(ps)))

def overlay(T,d):
    k = next(i for i in range(3) if abs(d[i])==1)
    i,j = [t for t in range(3) if t!=k]
    # The chart rows have cross product +/-d, so no additional area factor.
    X = d[k]*T[:,:,i]-d[i]*T[:,:,k]
    Y = d[k]*T[:,:,j]-d[j]*T[:,:,k]
    polys, lookup, pid = [], {}, []
    for x,y in zip(X.tolist(),Y.tolist()):
        p = hull(zip(x,y))
        if p not in lookup:
            lookup[p] = len(polys)
            polys.append(p)
        pid.append(lookup[p])
    breaks = set()
    segments = {}
    boxes = []
    for p in polys:
        ss = []
        for (x,y),(z,w) in zip(p,p[1:]+p[:1]):
            breaks.add(F(x))
            if x==z: continue
            m = F(w-y,z-x)
            s = (min(x,z),max(x,z),m,y-m*x)
            ss.append(s)
            segments[s] = None
        boxes.append(ss)
    for (a,b,m,c),(e,f,s,t) in it.combinations(segments,2):
        if m==s or max(a,e)>=min(b,f): continue
        r = (t-c)/(m-s)
        if max(a,e)<r<min(b,f): breaks.add(r)
    mass = defaultdict(F)
    xs = sorted(breaks)
    for a,b in zip(xs,xs[1:]):
        x = (a+b)/2
        events = defaultdict(set)
        for t,ss in enumerate(boxes):
            yy = [m*x+c for l,r,m,c in ss if l<x<r]
            if not yy: continue
            assert len(yy)==2 and yy[0]!=yy[1]
            for y in yy: events[y].add(t)
        active = set()
        last = None
        for y,ev in sorted(events.items()):
            if active: mass[tuple(sorted(active))] += (b-a)*(y-last)
            active.symmetric_difference_update(ev)
            last = y
        assert not active
    return pid,len(polys),dict(mass)

class Mesh:
    def __init__(self,n):
        self.n = n
        T = cells(n)
        self.T = T
        self.axes = [overlay(T,d) for d in D]
        self.off = np.cumsum([0]+[k for _,k,_ in self.axes])
        entries, lower = [], []
        def row(cols,lo):
            r = len(lower)
            entries.extend((r,int(c),s) for c,s in cols)
            lower.append(lo)
        for t in range(len(T)):
            row([(self.off[i]+p[t],1) for i,(p,k,m) in enumerate(self.axes)],1)
        self.weights, self.labels = [], []
        c = self.off[-1]
        for i,(p,k,mass) in enumerate(self.axes):
            assert sum(mass.values()) == F(n*n*int(tau[i]),2)
            for atom,area0 in mass.items():
                for j in atom: row([(c,1),(self.off[i]+j,-1)],0)
                self.weights.append(float(2*area0/n**2))
                self.labels.append(i)
                c += 1
        self.weights = np.array(self.weights)
        self.labels = np.array(self.labels)
        r,j,s = zip(*entries)
        A = coo_matrix((s,(r,j)),shape=(len(lower),c)).tocsc()
        self.cons = LinearConstraint(A,lower,np.inf)
        self.bounds = Bounds(np.zeros(c),np.ones(c))
        self.integral = np.r_[np.ones(self.off[-1]),np.zeros(c-self.off[-1])]
    def solve(self,lengths,limit):
        obj = np.r_[np.zeros(self.off[-1]),self.weights/lengths[self.labels]]
        res = milp(obj, integrality=self.integral, bounds=self.bounds, constraints=self.cons,
                   options={'time_limit':limit,'mip_rel_gap':0})
        if res.x is None: return res,None,None
        assigned = []
        for t in range(self.n**3):
            assigned.append(next(i for i,(p,k,m) in enumerate(self.axes)
                                 if res.x[self.off[i]+p[t]]>.5))
        a = []
        for i,(p,k,mass) in enumerate(self.axes):
            used = set(p[t] for t,j in enumerate(assigned) if j==i)
            a.append(sum((v for atom,v in mass.items() if not used.isdisjoint(atom)),F(0))
                     *F(2,self.n**2))
        return res,a,assigned

def gram(h):
    E = np.zeros((4,4))
    for (i,j),v in zip(pairs,h): E[i,j]=E[j,i]=v
    return (E[0,1:,None]+E[None,0,1:]-E[1:,1:])/2

def optimize_metric(a,h):
    a = np.array(list(map(float,a)))
    def f(t): return (a/np.sqrt(np.maximum(Q@t,1e-12))).sum()
    def jac(t): return (-.5*a/np.maximum(Q@t,1e-12)**1.5)@Q
    r = minimize(f,h,jac=jac,method='SLSQP',bounds=[(.0001,1)]*6,
                 constraints=[{'type':'ineq','fun':lambda t:np.linalg.eigvalsh(gram(t))-1e-5}],
                 options={'ftol':1e-12,'maxiter':250})
    return (r.x,f(r.x)) if r.success else (h,f(h))

def cutmetric(S,epsilon):
    h = np.array([int((i in S)!=(j in S)) for i,j in pairs])
    return epsilon*regular+(1-epsilon)*h

start = time.monotonic()
meshes = {}
for n in (2,4):
    M = meshes[n] = Mesh(n)
    print("mesh",n,"unique footprints",M.off[-1],"merged atoms",len(M.weights),flush=True)
    relaxed,a,_ = M.solve(tau,25)
    lower = getattr(relaxed,'mip_dual_bound',None)
    print("all-metrics relaxation: solver lower",lower,
          "exact incumbent",None if a is None else sum(v/int(t) for v,t in zip(a,tau)),
          "axis charges",a,flush=True)
    seeds = [regular,cutmetric({0,1},.2),cutmetric({0,2},.2),cutmetric({0},.2),
             cutmetric({0,3},.55),cutmetric({1},.55)]
    if a is not None: seeds.append(optimize_metric(a,regular)[0])
    seen = set()
    for h in seeds:
        for step in range(3):
            key = tuple(h.round(7))
            if key in seen: break
            seen.add(key)
            if time.monotonic()-start>235: break
            res,a,assign = M.solve(np.sqrt(Q@h),9)
            if a is None:
                print("no incumbent for",key,flush=True)
                break
            newh,val = optimize_metric(a,h)
            print("metric",np.round(h,3).tolist(),"cost",round(res.fun,8),
                  "after refit",round(val,10),"dual",round(res.mip_dual_bound,8),
                  "used",[i for i,v in enumerate(a) if v],flush=True)
            if val < .5-1e-8:
                print("candidate",assign,a,newh.tolist(),flush=True)
            h = newh
```
