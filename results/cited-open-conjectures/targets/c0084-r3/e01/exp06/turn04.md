```python
from collections import Counter, defaultdict
from functools import cache

# Certify the corank-six slice on parameter regions, not just at sampled tops.
# Each triple represents c + a*M + b*N for arbitrary integers M,N >= 0.
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def mul(k,x): return tuple(k*a for a in x)
def shift(x,k): return (x[0]+k,x[1],x[2])
def constant(x): return x[1:]==(0,0)
def floorby(x,k):
    assert x[1]%k==x[2]%k==0
    return (x[0]//k,x[1]//k,x[2]//k)

@cache
def strips(p):
    x,y=p
    return (floorby(x,4),floorby(y,4),floorby(sub(x,y),8),floorby(add(x,y),8))

def absform(f):
    if min(f)>=0: return f
    if max(f)<=0: return neg(f)
    raise ArithmeticError(('changing sign',f))

@cache
def length(p):
    a,b,c,d=map(absform,strips(p))
    return add(add(a,b),add(c,d))

def covers(p):
    x,y=p
    for j,f in enumerate(strips(p)):
        if f==(0,0,0): continue
        if f[0]>0 and min(f[1:])>=0:
            ks={(1,0,0),f}
        elif f[0]<0 and max(f[1:])<=0:
            ks={(0,0,0),shift(f,1)}
        else:
            raise ArithmeticError(('changing strip branch',f))
        # In a parallel-mirror dihedral coset the intrinsic lengths before
        # and after reflection are |f| and |2k-f-1| (at negative f too).
        # A non-extreme separating mirror drops intrinsic length by >=3,
        # hence cannot give an ambient cover (oriented graph embedding).
        for k in ks:
            h=mul(8,k)
            if j==0: z=(sub(h,x),y)
            if j==1: z=(x,sub(h,y))
            if j==2: z=(add(y,h),sub(x,h))
            if j==3: z=(sub(h,y),sub(h,x))
            diff=sub(length(p),length(z))
            assert constant(diff) and diff[0]>0, (p,z,diff)
            if diff[0]==1: yield z

def maximal(p):
    x,y=p
    for dx,dy in ((4,0),(0,-2)):
        v={2:dx,6:-dx,1:dy,7:-dy}
        z=(shift(x,v[x[0]%8]),shift(y,v[y[0]%8]))
        diff=sub(length(p),length(z))
        assert constant(diff) and abs(diff[0])==1
        if diff[0]<0: return False
    return True

def invariant(p):
    x,y=p
    return (y,x,add(x,y),sub(x,y))

def param_graph(m,n,mtail,ntail):
    # m_actual=m+M if mtail, n_actual=n+N if ntail, else fixed.
    top=((8*(m+n)+6,8*mtail,8*ntail),(-8*n-1,0,-8*ntail))
    L=(4*m+6*n+2,4*mtail,6*ntail)
    assert length(top)==L and maximal(top)
    layers=[{top}]
    above=defaultdict(set)
    for r in range(6):
        nxt=set()
        for p in layers[-1]:
            for z in covers(p):
                above[z].add(p)
                nxt.add(z)
        layers.append(nxt)

    index=[defaultdict(list) for _ in range(4)]
    for layer in layers:
        for p in layer:
            x,y=(a[0]%8 for a in p)
            for d,f,res in zip(index,invariant(p),(x,y,x,x)):
                d[f,res].append(p)

    # Prove that distinct symbolic keys never collide anywhere in the
    # quadrant. This certifies both vertex deduplication and mirror lookup.
    for d in index:
        forms=sorted({f for f,res in d})
        for a,b in zip(forms,forms[1:]):
            diff=sub(b,a)
            if not (diff[0]>0 and min(diff[1:])>=0):
                raise ArithmeticError(('key order not uniform',a,b))

    depth={p:r for r,layer in enumerate(layers) for p in layer}
    positive_above={}
    defect={}
    tally=Counter()
    for r,layer in enumerate(layers):
        for p in layer:
            x,y=(a[0]%8 for a in p)
            up=[z for d,f,res in zip(index,invariant(p),(-x,-y,y,-y))
                for z in d.get((f,res%8),()) if depth[z]<r]
            assert len(set(up))==len(up)
            q=len(up)-r
            assert q>=0
            defect[p]=q
            if q: positive_above[p]=p
            else:
                for z in above[p]:
                    if z in positive_above:
                        positive_above[p]=positive_above[z]
                        break
            if r==6 and maximal(p):
                if q: tag='positive_x'
                elif p not in positive_above: tag='regular_above'
                elif any(maximal(z) and defect[z]>0 for z in up): tag='caught'
                else:
                    def row(z):
                        return (tuple(f[0] for f in z),L[0]-depth[z],L[0]+defect[z])
                    print('COUNTEREXAMPLE m,n,L',m,n,L[0],
                          'rows=(4*g(1/2,1/4),length,degree)',
                          'x',row(p),'witness',row(positive_above[p]),
                          'upward',len(up),'maximal upward',[row(z) for z in up if maximal(z)],
                          flush=True)
                    raise SystemExit
                tally[tag]+=1
    return tally

def prove(K):
    classes=[(m,n,m==K,n==K) for m in range(K+1) for n in range(1,K+1)]
    classes.sort(key=lambda c:-sum(c[2:]))
    counts=defaultdict(Counter)
    for m,n,a,b in classes:
        length.cache_clear()
        strips.cache_clear()
        try:
            t=param_graph(m,n,a,b)
        except ArithmeticError as e:
            print('partition too coarse',K,m,n,a,b,e,flush=True)
            return False
        group=('tail' if a else 'fixed','tail' if b else 'fixed')
        counts[group]['parameter_classes']+=1
        counts[group].update(t)
    print('uniform corank-six classification; cutoff',K,flush=True)
    for k,v in sorted(counts.items()):
        print('m,n',k,dict(v))
    return True

for cutoff in (12,20,32):
    if prove(cutoff): break
else:
    print('uniform classification unresolved')
```
