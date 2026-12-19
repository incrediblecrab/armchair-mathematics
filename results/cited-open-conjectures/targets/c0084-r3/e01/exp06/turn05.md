```python
from itertools import product

# Complete the translation test uniformly using the two certified polygons.
# A cell has independent nonnegative integer parameters i, m-i, j, n-j
# with the specified lower bounds, then fixed residues modulo 2.
dirs = ((1,0),(-1,0),(0,1),(0,-1),(1,-1),(-1,1),(1,1),(-1,-1))

def hull(m,n,p):
    R,D = 2*(m+n)-2, 2*n+4*m-1
    even = dict(zip(dirs,(R+2,R,R+1,R-1+2*(n==0),D,D-2*(n==0),D,D-2)))
    return {d:even[d if not p else d[::-1]] for d in dirs}

def slacks(values):
    i,g,j,h = values
    m,n = i+g,j+h
    N,D = m+n,2*m+n
    x,y = 1-2*i,2*(i+j)
    targets = (2*m-1,2*m-1,2*g,2*m) if n==0 else (2*m,2*N-1,n+1,D)
    assert 2+sum(targets)==4*n+6*m+(2*g if n==0 else 2)
    result = []
    for axis,(x0,y0,dx,dy,p),t in zip(
            (True,True,False,False),
            ((x,y,2,0,1),(x,y,0,2,1),(x+1,y+1,2,2,0),(x+1,y-1,2,-2,0)),
            targets):
        lows,highs,zero = [],[],[]
        for (u,v),k in hull(m,n,p).items():
            c,r = u*dx+v*dy,k-u*x0-v*y0
            if c>0: highs.append(r//c)
            elif c<0: lows.append(-((-r)//c))
            else: zero.append(r)
        # Once the zero-slope constraints hold, the number of chord points
        # is max(0,min_{H,L}(H-L+1)). Exclude the center on each axial line.
        result.append((zero,[H-L+1-axis-t for H in highs for L in lows]))
    return result

def certify(name,lower,free,exact_directions):
    cells=0
    for residue in product(range(2),repeat=len(free)):
        base=list(lower)
        for k,r in zip(free,residue): base[k]+=r
        samples=[slacks(base)]
        for k in free:
            v=base.copy()
            v[k]+=2
            samples.append(slacks(v))
        # Every slack here is affine on this entire unbounded cell:
        # increasing a parameter by 2 changes each numerator of floor/ceil
        # division by a multiple of its divisor (2 or 4).
        for d in range(4):
            for part in (0,1):
                forms=list(zip(*(s[d][part] for s in samples)))
                for val,*increments in forms:
                    assert val>=0 and all(z>=val for z in increments), (name,base,d,part,forms)
                if part==1 and d in exact_directions:
                    assert any(all(z==0 for z in f) for f in forms), (name,base,d,'upper bound')
        cells+=1
    print(name,'certified unbounded parity cells:',cells)

certify('n=0, i<m: q=2(m-i)',(1,1,0,0),(0,1),range(4))
certify('n>j: q>=2',(1,0,0,1),(0,1,2,3),(1,3))
certify('n=j>=1, i<m: q>=2',(1,1,1,0),(0,1,2),(1,3))
print('remaining translations have i=m,j=n, hence x=w and q=0')

# Independent, small full-interval certificate for the proposed lost edge.
def step(p,s):
    X,Y=p
    du,dv={'a':(4,0),'b':(-1,1),'c':(0,-2)}[s]
    a={2:du,6:-du,1:dv,7:-dv}
    return X+a[X%8],Y+a[Y%8]

def word(s,p=(2,1)):
    for h in s: p=step(p,h)
    return p

def length(p):
    X,Y=p
    return abs(X//4)+abs(Y//4)+abs((X-Y)//8)+abs((X+Y)//8)

def mirror(p,z):
    X,Y=p; R,S=z
    if Y==S and (X+R)%8==0: return ('u=k',(X+R)//8)
    if X==R and (Y+S)%8==0: return ('v=k',(Y+S)//8)
    if X+Y==R+S and (R-Y)%8==0: return ('u-v=2k',(R-Y)//8)
    if X-Y==R-S and (R+Y)%8==0: return ('u+v=2k',(R+Y)//8)
    return None

topword='acbacbac'
B={(2,1):''}
for h in topword:
    for p,s in list(B.items()):
        z=step(p,h)
        if z not in B or len(s)+1<len(B[z]): B[z]=s+h
assert all(length(p)==len(s) for p,s in B.items())

def ns(p): return {z:mirror(p,z) for z in B if mirror(p,z) is not None}
def maximal(p): return all(length(step(p,h))<length(p) for h in 'ac')
x,xb,lift=map(word,('ac','acb','acbac'))
print('m=0,n=1, deletion positions 1..6; |I_w|',len(B))
for name,p in [('w',word(topword)),('x',x),('xb',xb),('xbac',lift)]:
    N=ns(p)
    print(name,'length',length(p),'degree',len(N),'mirror-family counts',
          tuple(sum(lab[0]==k for lab in N.values()) for k in ('u=k','v=k','u-v=2k','u+v=2k')),
          'maximal',maximal(p),'left mirror from x',mirror(x,p))
up=[z for z in ns(x) if length(z)>length(x)]
print('upward total',len(up),'exhaustive maximal upward (word,mirror,length,degree)',
      sorted((B[z],mirror(x,z),length(z),len(ns(z))) for z in up if maximal(z)))
```
