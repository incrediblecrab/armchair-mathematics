```python
# Identify the replacement and diagnose both halves in each of the two hits.
# eta identifies a coset; the regular weight u*rho identifies a literal element.
from collections import deque

adj = ((1,), (0,2), (1,3,5), (2,4), (3,), (2,))
sigma = (4,3,2,1,0,5)
blocks = {'a':(0,4), 'b':(1,3), 'c':(2,), 'd':(5,)}
def simple(i,p):
    v = list(p)
    v[i] = -p[i]
    for j in adj[i]:
        v[j] += p[i]
    return tuple(v)
def act(word,p):
    for i in reversed(word):
        p = simple(i,p)
    return p
def expand(f):
    return sum((blocks[c] for c in f), ())
eta, rho = (0,1,0,1,0,0), (1,)*6
wJ = (0,4,2,5,2)  # 15363
weights, word, maximum = [eta], {eta:()}, {eta:act(wJ,rho)}
for p in weights:
    for i in range(6):
        h = simple(i,p)
        if h not in word:
            weights.append(h)
            word[h] = (i,) + word[p]
            maximum[h] = simple(i,maximum[p])
assert len(weights) == len(set(maximum.values())) == 2160

fixed, fname = [eta], {eta:''}
for p in fixed:
    for c in blocks:
        h = act(blocks[c],p)
        if h not in fname:
            fname[h] = c+fname[p]
            fixed.append(h)
assert len(fixed) == 96

def ideal(w):
    I = {eta}
    for i in reversed(w):
        I |= {simple(i,p) for p in I}
    return I
roots = {tuple(int(i==j) for i in range(6)) for j in range(6)}
queue = deque(roots)
while queue:
    b = queue.popleft()
    for i in range(6):
        v = list(b)
        v[i] = sum(b[j] for j in adj[i])-b[i]
        h = tuple(v)
        if h not in roots:
            roots.add(h)
            queue.append(h)
B = sorted(b for b in roots if min(b)>=0)
assert len(B)==36
delta = {b:tuple(2*b[i]-sum(b[j] for j in adj[i]) for i in range(6)) for b in B}
def dot(p,b):
    return sum(x*y for x,y in zip(p,b))
def ref(b,p):
    k = dot(p,b)
    return tuple(x-k*y for x,y in zip(p,delta[b]))
def conjugate(b):
    return tuple(b[i] for i in sigma)
pairs = [(b,conjugate(b)) for b in B if b<conjugate(b)]
singles = [b for b in B if b==conjugate(b)]
assert len(singles)==len(pairs)==12 and all(dot(b,delta[c])==0 for b,c in pairs)
def bname(b):
    return ''.join(map(str,b))

for wf,xf in [('bcdcbcab','ab'),('bcdcbcabcdbcabcab','abcdbcabcab')]:
    w,x = (act(expand(f),eta) for f in (wf,xf))
    I = ideal(expand(wf))
    assert x in I and len(expand(wf))==len(word[w])
    L = len(wJ)+len(word[w])
    def D(p):
        return sum(ref(b,p) in I for b in B)
    def fQ(p):
        return (sum(ref(b,p) in I for b in singles)
                +sum(ref(b,ref(c,p)) in I for b,c in pairs)-len(wf)-4)
    def edge(b):
        h = ref(b,x)
        return (bname(b), dot(maximum[x],b)>0, h in I,
                ref(b,maximum[x])==maximum[h], D(h) if h in I else None)
    print('top,bottom=',wf,xf,'length(top),length(bottom),degree(bottom)=',
          L,len(word[x])+5,D(x),'folded bottom defect=',fQ(x))
    print('edge fields: simple-root coefficients, upward, inside, literal maximal, full degree')
    print('complete literal maximal upward list:',[e for b in B if all((e:=edge(b))[1:4])])
    for b,c in pairs:
        h = ref(b,ref(c,x))
        if h==x or h not in I or D(h)<=L or x not in ideal(word[h]):
            continue
        literal = ref(b,ref(c,maximum[x]))==maximum[h]
        print('split endpoint minimum, literal, length(max), degree, folded defect:',
              fname[h],literal,len(word[h])+5,D(h),fQ(h))
        print('constituents:',edge(b),edge(c))
```
