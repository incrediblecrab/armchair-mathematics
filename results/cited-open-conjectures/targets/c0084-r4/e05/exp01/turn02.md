```python
from itertools import product, combinations
from collections import Counter

# Independent F4 realization: v = g*(2 rho) in Euclidean coordinates.
S = "ABCD"
simple = ((0,1,-1,0), (0,0,1,-1), (0,0,0,1), (1,-1,-1,-1))
rho = (11,5,3,1)
def dot(a,b):
    return sum(i*j for i,j in zip(a,b))
def reflect(v,n):
    k, rem = divmod(2*dot(v,n), dot(n,n))
    assert rem == 0
    return tuple(i-k*j for i,j in zip(v,n))
def act(word,v=rho):
    for c in reversed(word):
        v = reflect(v,simple[S.index(c)])
    return v
def ideal(word,one,step):
    b = {one}
    for c in reversed(word):
        b |= {step(v,c) for v in b}
    return b
def fs(v,c):
    return reflect(v,simple[S.index(c)])

normals = [tuple(int(i==j) for i in range(4)) for j in range(4)]
for i,j in combinations(range(4),2):
    for sg in (-1,1):
        normals.append(tuple((k==i)+sg*(k==j) for k in range(4)))
normals += [(1,)+z for z in product((-1,1),repeat=3)]
assert len(set(normals)) == 24

word = {rho:""}
layer = [rho]
while layer:
    following = []
    for v in layer:
        for i,c in enumerate(S):
            u = reflect(v,simple[i])
            if u not in word:
                word[u] = c+word[v]
                following.append(u)
    layer = following
assert len(word)==1152
def desc(v):
    u = act(word[v][::-1])
    return ''.join(c for c,n in zip(S,simple) if dot(u,n)<0)
def subpositions(v,topword):
    pos = []
    for j,c in enumerate(topword,1):
        n = simple[S.index(c)]
        if dot(v,n)<0:
            pos.append(j)
            v = reflect(v,n)
    return tuple(pos) if v==rho else None

X = "ABCDCBACBDCB"
W = "BACBACBCDCBACBCDCBACBC"
Z = "BACBACBCDCBACBDCB"
x,w,z = map(act,(X,W,Z))
I = ideal(W,rho,fs)
deg = {v:sum(reflect(v,n) in I for n in normals) for v in I}
assert all(deg[v]>=len(W) for v in I)
assert all(len(u)==len(word[act(u)]) for u in (X,W,Z))
assert set(desc(x)) & set(desc(w)) == set("BC")
w0 = max(word,key=lambda v:len(word[v]))
print("F4 ideal size",len(I),"w0^-1*w (shortest word)",word[tuple(-i for i in w)],
      "w0=-Id on rho:",w0==tuple(-i for i in rho))
def missing(v):
    return [n for n in normals if reflect(v,n) not in I]
for tag,u in [('x',X),('w',W),('z',Z)]:
    v = act(u)
    print(tag,u,"v, length, degree, R-descents, missing normals:",v,len(word[v]),deg[v],desc(v),missing(v))
print("subword positions x in Z, Z in W:",subpositions(x,Z),subpositions(z,W))
print("all upward neighbors below w: (normal,left-reflection word,endpoint word,length,degree,descents,missing normals)")
ng = []
for n in normals:
    v = reflect(x,n)
    if v in I and len(word[v])>len(X):
        t = word[reflect(rho,n)]
        ng.append((len(word[v]),t,n,v))
for l,t,n,v in sorted(ng):
    print(n,t,word[v],l,deg[v],desc(v),missing(v))
assert len(ng)==10
assert {t for l,t,n,v in ng if set("BC")<=set(desc(v))} == {"B","C","BCB","CBC"}
assert all(deg[v]==22 for _,_,_,v in ng if set("BC")<=set(desc(v)))
print("shortest witnesses by membership in M_BC:")
for maximal in (False,True):
    choices = [(len(word[v]), word[v],v) for v in I if deg[v]>22 and
               (set("BC")<=set(desc(v))) == maximal and subpositions(x,word[v]) is not None]
    l,u,v = min(choices)
    print(maximal,u,v,l,deg[v],desc(v),subpositions(x,u),subpositions(v,W),missing(v))

# Check the exceptional pair's E6 lift independently, in coroot-pairing
# coordinates for vertices and simple-root coordinates for reflection labels.
D = "abcdef"
edges = ((1,), (0,2), (1,3,5), (2,4), (3,), (2,))
one = (1,)*6
def es(v,c):
    i = D.index(c)
    a = list(v)
    a[i] = -v[i]
    for j in edges[i]:
        a[j] += v[i]
    return tuple(a)
def ea(u,v=one):
    for c in reversed(u):
        v = es(v,c)
    return v
def el(v):
    l = 0
    while min(v)<0:
        i = next(i for i,a in enumerate(v) if a<0)
        v = es(v,D[i])
        l += 1
    assert v == one
    return l
def expand(u):
    return ''.join(dict(A="ae",B="bd",C="c",D="f")[c] for c in u)
todo = [(tuple(int(i==j) for j in range(6)),D[i]) for i in range(6)]
labels = dict(todo)
for r,t in todo:
    for i,c in enumerate(D):
        h = sum(r[j] for j in edges[i])-r[i]
        rr = r[:i]+(h,)+r[i+1:]
        if min(rr)>=0 and rr not in labels:
            labels[rr]=c+t+c
            todo.append((rr,labels[rr]))
assert len(labels)==36
ex,ew = expand(X),expand(W)
EI = ideal(ew,one,es)
for u in (ex,ew):
    v = ea(u)
    assert el(v)==len(u)
    print("E6 lift:",u,"length",el(v),"degree",sum(ea(t,v) in EI for t in labels.values()),
          "R-descents",''.join(c for c,k in zip(D,ea(u[::-1])) if k<0))
print("E6 lifted ideal size",len(EI))
```
