```python
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, isqrt, lcm
from collections import Counter
import random
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog

# Closed rational intervals with endpoints in 2^-160 Z, rounded outwards.
M = 1 << 160
Z = (0, 0)
def box(q):
    q = F(q)
    n, d = q.numerator*M, q.denominator
    return n//d, -((-n)//d)
def add(a,b): return a[0]+b[0], a[1]+b[1]
def sub(a,b): return a[0]-b[1], a[1]-b[0]
def mul(a,b):
    v = [x*y for x in a for y in b]
    return min(v)//M, -((-max(v))//M)
class Indeterminate(Exception): pass
def div(a,b):
    if b[0] <= 0 <= b[1]: raise Indeterminate
    return mul(a, (M*M//b[1], -((-M*M)//b[0])))
def isum(xs):
    s = Z
    for x in xs: s = add(s,x)
    return s
def mid(a): return (a[0]+a[1])/(2*M)

E4 = list(combinations(range(4),2))
matchings = [((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2))]
def cycles(V, w, lam, count):
    x = tuple(sum(lam[i]*V[i][k] for i in range(3)) for k in range(2))
    cov = sum(lam[i]*V[i][0]*V[i][1] for i in range(3))-x[0]*x[1]
    if not cov: return
    px = sum(w[i]*V[i][0]*V[i][1] for i in range(3))/cov
    p = tuple(w[i]-lam[i]*px for i in range(3))+(px,)
    if min(p)<=0: return
    count['unique positive laws'] += 1
    X = V+(x,)
    A,B = [sum(p[i]*X[i][k]**2 for i in range(4)) for k in range(2)]
    h,g = {},{}
    for i,j in E4:
        g[i,j] = X[i][1]*X[j][1]/B
        h[i,j] = 1+X[i][0]*X[j][0]/A+g[i,j]
    for e,f in matchings:
        count['omission systems tested'] += 1
        d = h[e]*g[f]-h[f]*g[e]
        if not d: continue
        s,t = (g[e]-g[f])/d,(h[e]-h[f])/d
        if t<=0: continue
        J = {(i,j):p[i]*p[j]*(1+s*h[i,j]-t*g[i,j]) for i,j in E4}
        assert J[e]==J[f]==0
        if min(J[k] for k in E4 if k not in (e,f))<=0: continue
        r = 1+t
        for i,k in product(range(4),range(2)):
            assert sum(J[tuple(sorted((i,j)))]*(X[i][k]-X[j][k])
                       for j in range(4) if j!=i)==p[i]*(1,r)[k]*X[i][k]
        yield x,p,A,B,r,J,(e,f)

def dictionary(V,r):
    # Each vertex has strictly inward negative drift: the assertion below
    # checks both ends of every side. Hence there are no normal tangencies.
    # For an incident hub K is the side parameter times the normal load.
    # For the opposite hub we isolate its unique root by opposite end signs.
    nodes = []
    def rational(x,hub=-1):
        nodes.append((tuple(map(box,x)), x, hub))
    for v in V: rational(v)
    for i in range(3):
        j,h = (i+1)%3,(i+2)%3
        u,v = V[i]
        du,dv = V[j][0]-u,V[j][1]-v
        assert all(dv*z[0]-du*r*z[1]>0 for z in (V[i],V[j]))
        for k in range(2):
            if V[i][k]*V[j][k]<0:
                y = -V[i][k]/(V[j][k]-V[i][k])
                rational((u+y*du,v+y*dv))
        hu,hv = V[h]
        poly = [(r-1)*du*dv,
                (r-1)*(u*dv+v*du)-r*hu*dv+hv*du,
                (r-1)*u*v-r*hu*v+hv*u]
        den = lcm(*(q.denominator for q in poly))
        a,b,c = (int(q*den) for q in poly)
        assert c*(a+b+c)<0
        if not a:
            y = F(-c,b)
        else:
            D = b*b-4*a*c
            sign = 1 if a+b+c>0 else -1
            root = isqrt(D)
            if root*root==D:
                y = F(-b+sign*root,2*a)
            else:
                n = isqrt(D*M*M)
                bounds = sorted(F(-b*M+sign*m,2*a*M) for m in (n,n+1))
                ybox = box(bounds[0])[0],box(bounds[1])[1]
                nodes.append(((add(box(u),mul(box(du),ybox)),
                               add(box(v),mul(box(dv),ybox))), None, h))
                continue
        assert 0<y<1
        rational((u+y*du,v+y*dv),h)
    assert len(nodes)==10
    return nodes

def lp(nodes,r,A,B):
    X = np.array([[mid(t) for t in n[0]] for n in nodes])
    n = len(X)
    es = list(combinations(range(n),2))
    N = n+len(es)+1
    H = np.zeros((2*n+1,N))
    H[-1,:n] = 1
    for i in range(n): H[2*i:2*i+2,i] = -X[i]*[1,float(r)]
    for k,(i,j) in enumerate(es,n):
        H[2*i:2*i+2,k] = X[i]-X[j]
        H[2*j:2*j+2,k] = X[j]-X[i]
    L = np.zeros((2,N)); L[:,:n] = -(X.T**2)/np.array([[float(A)],[float(B)]])
    L[:,-1] = 1
    c = np.zeros(N); c[-1] = -1
    ans = linprog(c,A_ub=L,b_ub=[0,0],A_eq=H,b_eq=np.r_[np.zeros(2*n),1],
                  method="highs-ds")
    if not ans.success: return X,None,None
    G = np.zeros((n,n))
    for k,(i,j) in enumerate(es,n): G[i,j] = G[j,i] = ans.x[k]
    for h in np.flatnonzero(ans.x[:n]<1e-11):
        z = G[h].copy()
        if z.sum()>0: G += np.outer(z,z)/z.sum()
        G[h,:] = G[:,h] = 0
        np.fill_diagonal(G,0)
    return X,ans.x[-1],G

def solve_box(H,y):
    n = len(H)
    C = [list(row)+[t] for row,t in zip(H,y)]
    for i in range(n):
        j = max(range(i,n),key=lambda j: abs(mid(C[j][i])))
        C[i],C[j] = C[j],C[i]
        if C[i][i][0]<=0<=C[i][i][1]: raise Indeterminate
        for j in range(i+1,n):
            if C[j][i]==Z: continue
            z = div(C[j][i],C[i][i])
            for k in range(i+1,n+1):
                C[j][k] = sub(C[j][k],mul(z,C[i][k]))
    x = [Z]*n
    for i in reversed(range(n)):
        x[i] = div(sub(C[i][-1],isum(mul(C[i][j],x[j])
                       for j in range(i+1,n))),C[i][i])
    return x

def certify_primal(nodes,r,A,B,G):
    # On each massive site first impose zero torque against its load;
    # force magnitude then gives its mass. Floating LP chooses edges only.
    n = len(nodes)
    edges = [(i,j) for i,j in combinations(range(n),2) if G[i,j]>1e-12*G.max()]
    used = sorted({i for e in edges for i in e})
    if not used: raise Indeterminate
    X = [v[0] for v in nodes]
    loads = [(u,mul(box(r),v)) for u,v in X]
    T = []
    for i in used:
        row = []
        for e in edges:
            if i not in e:
                row.append(Z); continue
            j = sum(e)-i
            xi,xj = nodes[i][1],nodes[j][1]
            if nodes[i][2]==j:
                val = Z
            elif xi is not None and xj is not None:
                val = box((xi[0]-xj[0])*r*xi[1]-(xi[1]-xj[1])*xi[0])
            else:
                val = sub(mul(sub(X[i][0],X[j][0]),loads[i][1]),
                          mul(sub(X[i][1],X[j][1]),loads[i][0]))
            row.append(val)
        if any(t!=Z for t in row): T.append(row)
    m = len(T)
    if m>=len(edges): raise Indeterminate
    if m:
        mat = np.array([[mid(z) for z in row] for row in T])
        scale = np.abs(mat).max(axis=1)
        if min(scale)==0: raise Indeterminate
        piv = list(map(int,qr(mat/scale[:,None],pivoting=True,mode='economic')[2][:m]))
    else: piv = []
    free = [k for k in range(len(edges)) if k not in piv]
    fixed = {k:F(float(G[edges[k]]/G.max())).limit_denominator(10**9) for k in free}
    J = [Z]*len(edges)
    for k,q in fixed.items(): J[k] = box(q)
    y = [sub(Z,isum(mul(row[k],J[k]) for k in free)) for row in T]
    for k,q in zip(piv,solve_box([[row[k] for k in piv] for row in T],y)): J[k]=q
    if min(z[0] for z in J)<=0: raise Indeterminate
    p = {}
    for i in used:
        t = max(range(2),key=lambda t: abs(mid(loads[i][t])))
        force = isum(mul(J[k],sub(X[i][t],X[sum(e)-i][t]))
                     for k,e in enumerate(edges) if i in e)
        p[i] = div(force,loads[i][t])
    if min(z[0] for z in p.values())<=0: raise Indeterminate
    mass = isum(p.values())
    ratios = [div(isum(mul(p[i],mul(X[i][t],X[i][t])) for i in used),
                  mul(box(target),mass)) for t,target in enumerate((A,B))]
    lower = F(min(z[0] for z in ratios),M)
    if lower<1: raise Indeterminate
    return lower, (edges,[edges[k] for k in piv],[(edges[k],str(q)) for k,q in fixed.items()])

def certify_dual(nodes,X,r,A,B):
    n = len(X); rows=[]; rhs=[]
    for i in range(n):
        z = np.zeros(2*n+2)
        z[2*i:2*i+2]=X[i]*[1,float(r)]
        z[-2]=X[i,0]**2/float(A)-X[i,1]**2/float(B); z[-1]=-1
        rows.append(z); rhs.append(-X[i,1]**2/float(B))
    for i,j in combinations(range(n),2):
        z=np.zeros(2*n+2); z[2*i:2*i+2]=X[j]-X[i]; z[2*j:2*j+2]=X[i]-X[j]
        rows.append(z); rhs.append(0)
    c=np.zeros(2*n+2); c[-1]=1
    a=linprog(c,A_ub=rows,b_ub=rhs,bounds=[(None,None)]*(2*n)+[(0,1),(None,None)])
    if not a.success or a.fun>=1: return None
    eps=(1-a.fun)/(8*max(1,np.max(X[:,0]**2+float(r)*X[:,1]**2)))
    U=[[F(float(a.x[2*i+k]+eps*X[i,k])) for k in range(2)] for i in range(n)]
    alpha=F(float(a.x[-2]))
    Y=[z[0] for z in nodes]
    for i,j in combinations(range(n),2):
        w=isum(mul(box(U[i][k]-U[j][k]),sub(Y[i][k],Y[j][k])) for k in range(2))
        if w[0]<0: return None
    bounds=[]
    for i,(u,v) in enumerate(Y):
        bounds.append(isum([mul(box(alpha/A),mul(u,u)),mul(box((1-alpha)/B),mul(v,v)),
                            mul(box(U[i][0]),u),mul(box(r*U[i][1]),v)])[1])
    C=F(max(bounds),M)
    if C<1: return alpha,C,U

def parameters():
    grid = (F(1,2),F(1),F(2),F(3))
    for a,b,c,d in product(grid,repeat=4):
        for i in range(1,6):
            for j in range(1,7-i):
                yield a,b,c,d,(F(i,7),F(j,7),F(7-i-j,7))
    rng = random.Random(27031)
    vals = tuple(map(F,('1/5','1/3','1/2','2/3','1','3/2','2','3','5','8')))
    for _ in range(12000):
        a,b,c,d=rng.choices(vals,k=4)
        D=rng.choice((5,7,11,19,37))
        i,j=sorted(rng.sample(range(1,D),2))
        yield a,b,c,d,(F(i,D),F(j-i,D),F(D-j,D))

def run():
    count=Counter(); omitted=Counter(); seen=set(); unresolved=[]; closest=None
    for a,b,c,d,lam in parameters():
        if a*d<=b*c: continue
        V=((F(1),F(1)),(-a,b),(c,-d))
        if len({sum((V[i][k]-V[j][k])**2 for k in range(2))
                for i,j in combinations(range(3),2)})<3: continue
        key=V,lam
        if key in seen: continue
        seen.add(key)
        w=(a*d-b*c,c+d,a+b); w=tuple(y/sum(w) for y in w)
        for x,p,A,B,r,J,omit in cycles(V,w,lam,count):
            count['positive cycles']+=1; omitted[omit]+=1
            nodes=dictionary(V,r)
            X,g,G=lp(nodes,r,A,B)
            case=(V,x,r,A,B,p,{e:h for e,h in J.items() if h})
            if g is not None and g<1:
                dual=certify_dual(nodes,X,r,A,B)
                if dual is not None:
                    print("EXACT SEPARATION",case,"alpha,C,U",dual); return
            try:
                if G is None: raise Indeterminate
                lo,cert=certify_primal(nodes,r,A,B,G)
                count['exact dictionary domination certificates']+=1
                if closest is None or lo<closest[0]: closest=(lo,case,cert,g)
            except Indeterminate:
                count['unresolved']+=1
                if len(unresolved)<5: unresolved.append((case,g))
    print("distinct scalene triangle/interior inputs",len(seen))
    print(dict(count)); print("omissions",dict(omitted))
    print("smallest certified lower ratio, case, dictionary basis, floating optimum:",closest)
    print("first unresolved:",unresolved)
run()
```
