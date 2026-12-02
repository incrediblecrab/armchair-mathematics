```python
from functools import cache
from itertools import product, permutations
from collections import Counter
import math
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q, M = s.Rational, s.Matrix

@cache
def parts(d):
    return tuple((a,b,d-a-b) for a in range(d,-1,-1)
                 for b in range(min(a,d-a),-1,-1) if 0 <= d-a-b <= b)

@cache
def orbit(d):
    return M([[len(set(permutations(p))) for p in parts(d)]])

@cache
def mult_table(d,e):
    I = {p:i for i,p in enumerate(parts(d))}
    J = {p:j for j,p in enumerate(parts(e))}
    table = []
    for p in parts(d+e):
        cnt = Counter()
        for u in product(*(range(v+1) for v in p)):
            if sum(u) == d:
                v = tuple(a-b for a,b in zip(p,u))
                cnt[I[tuple(sorted(u,reverse=True))], J[tuple(sorted(v,reverse=True))]] += 1
        table.append(tuple((i,j,n) for (i,j),n in cnt.items()))
    return table

def mul(d,e,A,B):
    return M([sum(n*A[i]*B[j] for i,j,n in row) for row in mult_table(d,e)])

@cache
def schurs(d):
    # Three-variable Schur branching through two interlacing rows.
    cols = []
    for a,b,c in parts(d):
        v = M([sum(i+j == u+w and j <= u <= i
                   for i in range(b,a+1) for j in range(c,b+1))
               for u,w,_ in parts(d)])
        dim = (a-b+1)*(a-c+2)*(b-c+1)//2
        assert (orbit(d)*v)[0] == dim
        cols.append(v/dim)
    return M.hstack(*cols)

def dom(p,q):
    return p[0] >= q[0] and p[2] <= q[2]

def label(p):
    return ''.join(map(str,p))

gens = []
for d in range(1,10):
    S = schurs(d)
    for i,p in enumerate(parts(d)):
        gens.append((d,label(p),S[:,i]))
        for j,q in enumerate(parts(d)):
            if p != q and dom(p,q) and not any(
                r not in (p,q) and dom(p,r) and dom(r,q) for r in parts(d)
            ):
                gens.append((d,label(p)+'-'+label(q),S[:,i]-S[:,j]))

def source(d):
    names, cols = [], []
    def visit(deg,start,A,word):
        if deg == d:
            names.append(word)
            cols.append(A)
            return
        for j in range(start,len(gens)):
            e,name,B = gens[j]
            if deg+e > d:
                break
            visit(deg+e,j,mul(deg,e,A,B),word+(name,))
    visit(0,0,M([1]),())
    return names, schurs(d).inv()*M.hstack(*cols)

@cache
def g(d,t):
    # Value and tau-derivative of [z^d] prod_i (1-x_i*z)^(-tau).
    w, dw = [s.Integer(1)], [s.Integer(0)]
    for j in range(d):
        w.append(w[-1]*(t+j)/(j+1))
        dw.append((dw[-1]*(t+j)+w[-2])/(j+1))
    v, dv = [], []
    for a,b,c in parts(d):
        v.append(w[a]*w[b]*w[c])
        dv.append(dw[a]*w[b]*w[c]+w[a]*dw[b]*w[c]+w[a]*w[b]*dw[c])
    return M(v),M(dv)

def gp(d,e,t):
    a,da = g(d,t)
    b,db = g(e,t)
    return mul(d,e,a,b), mul(d,e,da,b)+mul(d,e,a,db)

def eliminate(A,B,i):
    v,dv = A
    w,dw = B
    c = v[i]/w[i]
    dc = (dv[i]-c*dw[i])/w[i]
    return v-c*w, dv-c*dw-dc*w

def normalize(d,A):
    v,dv = A
    z,dz = (orbit(d)*v)[0],(orbit(d)*dv)[0]
    return v/z,(dv-v*dz/z)/z

def target(k,t):
    d = k+2
    # Horizontal Pieri: the three products span precisely
    # P_(d), P_(d-1,1), P_(d-2,2). Eliminate in monic triangular order.
    top = g(d,t)
    mid = eliminate(gp(k+1,1,t),top,0)
    upper = eliminate(eliminate(gp(k,2,t),top,0),mid,1)
    v,dv = g(k-1,t)
    I = {p:i for i,p in enumerate(parts(k-1))}
    def det_shift(w):
        return M([w[I[tuple(a-1 for a in p)]] if p[2] else 0 for p in parts(d)])
    u,du = normalize(d,upper)
    l,dl = normalize(d,(det_shift(v),det_shift(dv)))
    inv = schurs(d).inv()
    return inv*(u-l), inv*(du-dl)

def floats(A):
    return np.array(A.tolist(),dtype=float)

def show(v):
    return ' '.join(map(str,v))

for k in range(4,8):
    d = k+2
    names,G = source(d)
    F,D = target(k,s.Integer(1))
    i,j = (parts(d).index(p) for p in ((k,2,0),(k,1,1)))
    assert F == s.eye(len(F))[:,i]-s.eye(len(F))[:,j] and sum(D) == 0
    print('\nk =',k,'basis =',list(map(label,parts(d))),
          'degree-product count =',G.cols,flush=True)
    print("F'(1) in normalized Schurs:",show(D),flush=True)

    # Floating optimization only proposes certificates; every conclusion below
    # requires rational identities or inequalities on the original columns.
    A = floats(G)
    scale = np.max(np.abs(A),axis=0)
    assert np.min(scale) > 0
    A = A/scale
    b = floats(D).ravel()
    lp = linprog(b,A_ub=-A.T,b_ub=np.zeros(G.cols),
                 A_eq=floats(F.T),b_eq=[0],bounds=(0,1),method='highs-ds')
    assert lp.success,lp.message
    found = False
    for den in (32,1024,10**5,10**8):
        f = M([Q(float(x)).limit_denominator(den) for x in lp.x])
        if f.dot(F) != 0 or f.dot(D) >= 0:
            continue
        vals = f.T*G
        if min(vals) < 0:
            continue
        z = math.lcm(*(int(x.q) for x in f))
        f = f*z
        f = f/math.gcd(*(int(x) for x in f))
        vals = f.T*G
        h = s.Integer(1)
        while True:
            T,_ = target(k,1+h)
            if f.dot(T) < 0:
                break
            h /= 2
        print('SEPARATOR: L(S_p) =',show(f))
        print("L(F(1)) =",f.dot(F),"L(F'(1)) =",f.dot(D),
              "; scale L by",max(1,-1/f.dot(D)),"for the <= -1 constraint")
        print('all product slacks: min =',min(vals),'zeros =',list(vals).count(0),
              'smallest positive =',min(x for x in vals if x>0))
        print('tau =',1+h,'F(tau) =',show(T),'L(F(tau)) =',f.dot(T),flush=True)
        found = True
        break
    if found:
        continue

    # Alternative certificate: F' = sum a_i G_i - c F, all a_i,c >= 0.
    # Pure Schur products can be omitted here since the target vanishes at 1.
    for maxlen in range(1,d+1):
        ids = [r for r,w in enumerate(names) if len(w)<=maxlen and any('-' in x for x in w)]
        H = G[:,ids].row_join(-F)
        B = floats(H)
        B /= np.max(np.abs(B),axis=0)
        pr = linprog(np.ones(H.cols),A_eq=B,b_eq=b,bounds=(0,None),method='highs-ds')
        if not pr.success:
            continue
        ix = np.flatnonzero(pr.x > 1e-10).tolist()
        try:
            sol,params = H[:,ix].gauss_jordan_solve(D)
        except ValueError:
            continue
        sol = sol.xreplace({p:0 for p in params})
        if min(sol)<0 or H[:,ix]*sol != D:
            continue
        print("EXACT INFEASIBILITY: F'(1) is the following sum:")
        for r,v in zip(ix,sol):
            print(' ',v,'*',names[ids[r]] if r<len(ids) else '[-F(1)]')
        found = True
        break
    if not found:
        print('UNRESOLVED: numerical optimum',lp.fun,'row',lp.x,flush=True)
```
