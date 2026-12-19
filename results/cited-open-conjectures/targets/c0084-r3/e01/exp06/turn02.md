```python
from collections import Counter

A = (1, 0)  # common fixed point of a,c; its stabilizer is W_J
U,V,P,Q = 'abcb','acbacb','babc','bacbac'

def left(s,p):
    x,y=p
    return (2-x,y) if s=='a' else (y,x) if s=='b' else (x,-y)

def image(w,p=A):
    for s in reversed(w):
        p=left(s,p)
    return p

def cosets(w):
    B={A}
    for s in reversed(w):
        B |= {left(s,p) for p in B}
    return B

def coords(p):
    x,y=p
    return (x,y,x-y,x+y)

def bounds(B):
    cols=list(zip(*(coords(z) for z in B)))
    return tuple((min(col),max(col)) for col in cols)

def polygon(B):
    ans=[]
    for parity in (0,1):
        C={z for z in B if z[0]%2==parity}
        if not C:
            ans.append(None)
            continue
        H=bounds(C)
        holes=[(x,y) for x in range(H[0][0],H[0][1]+1,2)
               for y in range(H[1][0],H[1][1]+1,2)
               if all(l<=v<=h for v,(l,h) in zip(coords((x,y)),H))
               and (x,y) not in C]
        ans.append((H,len(holes),holes[:3]))
    return ans

def degree(B,p):
    # The two axis reflections fixing p count separately. Each other
    # allowed point contributes one left mirror, not a coset multiplicity.
    x,y=p
    pieces=[sum(v==y and u!=x for u,v in B),
            sum(u==x and v!=y for u,v in B),
            sum(u-v==x-y and (u-x)%2==1 for u,v in B),
            sum(u+v==x+y and (u-x)%2==1 for u,v in B)]
    return 2+sum(pieces),tuple(pieces)

for n,m in [(0,1),(0,2),(0,3),(1,1),(1,2),(2,1),(2,2),(3,2),(2,3),(3,4),(4,3)]:
    w=P*n+Q*m
    B=cosets(w)
    print('translations n,m',n,m,'L',len(w),'hulls',polygon(B))
    rows=[]
    for i in range(1,m+1):
        row=[]
        for j in range(n+1):
            p=image(P*j+Q*i)
            d,pieces=degree(B,p)
            row.append((d-len(w),pieces))
        rows.append(row)
    print('q and (horizontal,vertical,diff,sum) rows i=1..m cols j=0..n',rows)

def right(p,s):
    X,Y=p
    dx,dy={'a':(4,0),'b':(-1,1),'c':(0,-2)}[s]
    f={2:dx,6:-dx,1:dy,7:-dy}
    return X+f[X%8],Y+f[Y%8]

def alc(w,p=(2,1)):
    for s in w: p=right(p,s)
    return p

def length(p):
    X,Y=p
    return abs(X//4)+abs(Y//4)+abs((X-Y)//8)+abs((X+Y)//8)

def center(p):
    def one(z):
        f,base={2:(1,2),6:(-1,-2),1:(0,1),7:(0,-1)}[z%8]
        return f+(z-base)//4
    return tuple(map(one,p))

def maximal(p):
    return all(length(right(p,s))<length(p) for s in 'ac')

def aff(p):
    return tuple(({2:'u',6:'-u',1:'v',7:'-v'}[z%8],
                  (z-{2:2,6:-2,1:1,7:-1}[z%8])//4) for z in p)

for m,n in [(0,1),(0,2),(1,1),(1,2),(2,2),(3,3),(8,7)]:
    pref=U*m+V*n
    w=pref+'ac'
    x=alc(U*m+V*(n-1)+'ac')
    g=cosets(w)
    B={(2,1)}
    for r,s in enumerate(w,1):
        B={z for p in B for z in (p,right(p,s)) if length(z)>=r-6}
    def labels(p,z):
        X,Y=p; R,S=z
        return ((Y==S and (X+R)%8==0) or (X==R and (Y+S)%8==0)
             or (X+Y==R+S and (R-Y)%8==0) or (X-Y==R-S and (R+Y)%8==0))
    def row(p):
        d,pieces=degree(g,center(p))
        return (length(p),d,pieces)
    ups=sorted(z for z in B if length(z)>length(x) and labels(x,z))
    bx=right(x,'b')
    lift=alc('bac',x)
    print('last V deleted m,n',m,n,'L',len(w),'x',aff(x),row(x),
          'xb',aff(bx),row(bx),'lift',aff(lift),row(lift),
          'lift_below',lift in B,'lift_edge',labels(x,lift),
          'maximal_neighbors',[(aff(z),row(z)) for z in ups if maximal(z)],
          'all_upward',len(ups))
```
