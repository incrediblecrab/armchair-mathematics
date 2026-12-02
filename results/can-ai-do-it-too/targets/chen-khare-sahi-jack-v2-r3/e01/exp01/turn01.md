```python
from fractions import Fraction as Q
from functools import cache
from itertools import accumulate, combinations, combinations_with_replacement
from collections import Counter
from math import comb, factorial, gcd, lcm, prod
import networkx as nx

@cache
def shapes(n, d, w):
    return tuple(sorted((a[::-1] for a in combinations_with_replacement(range(w+1), n)
                         if sum(a) == d), reverse=True))

@cache
def covers(S):
    p = [tuple(accumulate(a)) for a in S]
    below = [{j for j in range(i+1, len(S)) if all(x >= y for x,y in zip(u,p[j]))}
             for i,u in enumerate(p)]
    return tuple((i,j) for i in range(len(S)) for j in sorted(below[i])
                 if not any(j in below[k] for k in below[i]))

def name(a):
    return ''.join(str(v) for v in a if v) or '0'

def sub(x,y):
    return [a-b for a,b in zip(x,y)]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

@cache
def squeezes(S):
    ix = {a:i for i,a in enumerate(S)}
    out = []
    for a in S:
        c = Counter()
        for u,v in combinations(range(len(a)),2):
            k = a[u]-a[v]
            for s in range(1,k):
                z = list(a)
                z[u] -= s
                z[v] += s
                c[ix[tuple(sorted(z,reverse=True))]] += Q(k,2)
        out.append(c)
    return out

@cache
def jacks(S,t):
    # Triangular Jack differential operator in M_a = m_a/m_a(1) coordinates.
    n = len(S[0])
    h = [sum(v*(v-1)//2 + t*(n-i-1)*v for i,v in enumerate(a)) for a in S]
    rows = []
    for i,a in enumerate(S):
        c = [Q(0)]*len(S)
        c[i] = Q(1)
        for k in range(i,len(S)):
            if not c[k]:
                continue
            if k != i:
                c[k] /= h[i]-h[k]
            for j,v in squeezes(S)[k].items():
                c[j] += c[k]*t*v
        total = sum(c)
        orbit = factorial(n)//prod(factorial(k) for k in Counter(a).values())
        hook = prod((j+(n-r)*t)/(v-j-1+(1+sum(u>j for u in a[r+1:]))*t)
                    for r,v in enumerate(a) for j in range(v))
        assert orbit*total == hook
        rows.append(tuple(v/total for v in c))
    return rows

def in_jack(row,B):
    r = list(row)
    x = []
    for i,u in enumerate(B):
        v = r[i]/u[i]
        x.append(v)
        if v:
            for j in range(i,len(r)):
                r[j] -= v*u[j]
    assert not any(r)
    return x

def multiplied_rows(small, S, k, t):
    ix = {a:i for i,a in enumerate(S)}
    n = len(S[0])
    denom = comb(n,k)
    kernel = []
    for a in small:
        c = Counter()
        for J in combinations(range(n),k):
            z = list(a)
            for i in J:
                z[i] += 1
            c[ix[tuple(sorted(z,reverse=True))]] += 1
        kernel.append([(j,Q(v,denom)) for j,v in c.items()])
    out = []
    for row in jacks(small,t):
        m = [Q(0)]*len(S)
        for coef,entries in zip(row,kernel):
            if coef:
                for j,p in entries:
                    m[j] += coef*p
        assert sum(m) == 1
        out.append(in_jack(m,jacks(S,t)))
    return out

def cone_flow(edges,b):
    # Exact feasibility in the cone of single differences, via integer flows.
    L = lcm(*(x.denominator for x in b))
    v = [int(x*L) for x in b]
    supply = sum(max(0,x) for x in v)
    s,t = len(b),len(b)+1
    G = nx.DiGraph()
    for i,j in edges:
        G.add_edge(i,j,capacity=supply)
    for i,x in enumerate(v):
        if x>0:
            G.add_edge(s,i,capacity=x)
        if x<0:
            G.add_edge(i,t,capacity=-x)
    val,f = nx.maximum_flow(G,s,t)
    if val != supply:
        return None
    return [Q(f[i][j],L) for i,j in edges]

def full_cone(C,b):
    # Exact Phase I, Bland pivots. The last coordinate is redundant (sum zero).
    m,r = len(C),len(b)-1
    sign = [1 if v>=0 else -1 for v in b[:-1]]
    T = [[sign[i]*c[i] for c in C]+[Q(i==k) for k in range(r)]+[abs(b[i])]
         for i in range(r)]
    basis = list(range(m,m+r))
    red = [-sum(row[j] for row in T) for j in range(m)]+[Q(0)]*r+[-sum(abs(x) for x in b[:-1])]
    while True:
        j = next((k for k,x in enumerate(red[:-1]) if x<0),None)
        if j is None:
            break
        _,_,i = min((row[-1]/row[j],basis[i],i) for i,row in enumerate(T) if row[j]>0)
        pivot = [x/T[i][j] for x in T[i]]
        for k,row in enumerate(T):
            if k != i and row[j]:
                a = row[j]
                T[k] = [x-a*y for x,y in zip(row,pivot)]
        a = red[j]
        red = [x-a*y for x,y in zip(red,pivot)]
        T[i],basis[i] = pivot,j
    if red[-1] == 0:
        x = [Q(0)]*m
        for row,k in zip(T,basis):
            if k<m:
                x[k] = row[-1]
        return x,None
    f = [s*(red[m+i]-1) for i,s in enumerate(sign)]+[Q(0)]
    D = lcm(*(v.denominator for v in f))
    f = [int(v*D) for v in f]
    g = gcd(*f)
    f = [v//g for v in f]
    assert min(dot(f,c) for c in C)>=0 and dot(f,b)<0
    return None,f

best_bad = None
samples = {}
for b in range(1,5):
    d = 2*b+4
    for n in (b+3,b+4):
        S = shapes(n,d,3)
        E = covers(S)
        primary = ((3,)+(2,)*b+(1,)+(0,)*(n-b-2),
                   (2,)*(b+2)+(0,)*(n-b-2))
        assert tuple(S.index(a) for a in primary) in E
        for sig,tau in ((Q(1,2),Q(2)),(Q(1),Q(3,2))):
            B = jacks(S,sig)
            V = [in_jack(row,B) for row in jacks(S,tau)]
            C,labels = [],[]
            for i,j in E:
                C.append([Q((k==i)-(k==j)) for k in range(len(S))])
                labels.append((0,name(S[i]),name(S[j])))
            for k in range(1,min(n,d-1)+1):
                small = shapes(n,d-k,2)
                if len(small)<2:
                    continue
                W = multiplied_rows(small,S,k,sig)
                for i,j in covers(small):
                    C.append(sub(W[i],W[j]))
                    labels.append((k,name(small[i]),name(small[j])))
            assert all(sum(c)==0 for c in C)
            counts = Counter()
            for i,j in sorted(E,key=lambda e:(S[e[0]],S[e[1]])!=primary):
                target = sub(V[i],V[j])
                assert sum(target)==0
                isp = (S[i],S[j])==primary
                key = (n,d,str(sig),str(tau),name(S[i]),name(S[j]))
                x = cone_flow(E,target)
                if x is not None:
                    status = 'JC'
                    x += [Q(0)]*(len(C)-len(E))
                else:
                    x,f = full_cone(C,target)
                    status = 'products' if x is not None else 'OUT'
                counts[(S[i][0],status)] += 1
                if isp:
                    primary_status = status
                if x is not None:
                    assert min(x)>=0 and all(sum(v*c[k] for v,c in zip(x,C) if v)==u
                                              for k,u in enumerate(target))
                    if (isp or status=='products') and (isp,status) not in samples:
                        samples[isp,status] = (key,[(l,str(v)) for l,v in zip(labels,x) if v])
                else:
                    priority = (not isp,len(S),max(map(abs,f)),sum(map(abs,f)),n)
                    if best_bad is None or priority < best_bad[0]:
                        best_bad = (priority,key,[name(a) for a in S],f,
                                    list(map(str,target)),str(dot(f,target)),
                                    [(l,str(dot(f,c))) for l,c in zip(labels,C)])
            print('GRID',n,d,str(sig),str(tau),'shapes/columns',len(S),len(C),
                  'primary',primary_status,'(upper width,status):',dict(counts),flush=True)

for k,v in samples.items():
    print('DECOMPOSITION',k,v)
if best_bad is not None:
    _,key,order,f,target,value,slacks = best_bad
    print('COUNTEREXAMPLE (n,d,sigma,tau,lambda,mu)',key)
    print('normalized sigma-Jack coordinate order',order)
    print('integer functional',f)
    print('target coordinates',target,'functional on target',value)
    print('all generator values ((elementary degree,upper,lower),value)',slacks)
else:
    print('Every tested difference has an exactly verified nonnegative decomposition.')
```
