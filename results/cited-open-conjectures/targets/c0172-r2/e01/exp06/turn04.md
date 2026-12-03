```python
from itertools import product
from collections import Counter
from time import monotonic

# A sufficient transfer for arbitrary partial marking of EVERY interior sleeve:
# make all sleeve faces rainbow, but do not use their guards to satisfy anyone.
# Unlike intersecting different words' frontiers, retain each word's own set.
def perm(x):
    a = list(dict.fromkeys(x))
    a += sorted(set(range(4)) - set(a))
    return tuple(a.index(c) for c in range(4))

def canon(x):
    p = perm(x)
    return tuple(p[c] for c in x)

R = [x for x in product(range(4), repeat=5)
     if all(x[i] != x[i-1] for i in range(5))]
T = sorted(set(map(canon, R)))
ti = {t:i for i,t in enumerate(T)}
def bit(i,c):
    return 1 << (4*i+c)
def query(t, cross, p=(0,1,2,3)):
    ans = 0
    for i in range(5):
        seen = {t[i-1], t[(i+1)%5], *cross[i]}
        if t[i] not in seen:
            ans |= sum(bit(i,p[c]) for c in range(4)
                       if c != t[i] and c not in seen)
    return ans

Q, ids, covers = [], [], []
n = 0
for t in T:
    choices = []
    for i in range(5):
        cs = sorted(set(range(4)) - {t[i-1],t[i],t[(i+1)%5]})
        choices.append([sum(bit(i,c) for j,c in enumerate(cs) if m>>j&1)
                        for m in range(1<<len(cs))])
    qs = sorted(map(sum, product(*choices)))
    Q.append(qs)
    ids.append({q:n+j for j,q in enumerate(qs)})
    covers.append({q:sum(1<<(n+j) for j,v in enumerate(qs) if not v&q)
                   for q in qs})
    n += len(qs)
base = 0
for i,t in enumerate(T):
    if len(set(t))==3:
        c, = set(range(4))-set(t)
        base |= covers[i][query(t,[(c,)]*5)]
assert n==960 and base.bit_count()==160

K = [k for k in product(range(5),repeat=5) if sum(k)==5 and
     k==min(k[s:]+k[:s] for s in range(5))]
meta = [(r,ti[canon(r)],perm(r)) for r in R]
trans = {}
for k in K:
    e=set()
    j=0
    for i,d in enumerate(k):
        e.update((i,(j+h)%5) for h in range(d+1))
        j+=d
    a = [[j for ii,j in e if ii==i] for i in range(5)]
    b = [[i for i,jj in e if jj==j] for j in range(5)]
    pairs = {}
    for it,t in enumerate(T):
        for r,ir,p in meta:
            if any(t[i]==r[j] for i,j in e):
                continue
            l=query(t,[[r[j] for j in z] for z in a])
            v=query(r,[[t[i] for i in z] for z in b],p)
            out=covers[it][l]
            pairs[out]=pairs.get(out,0) | 1<<ids[ir][v]
    trans[k]=list(pairs.items())
def pred(k,s):
    z=0
    for out,test in trans[k]:
        if s&test:
            z |= out
    return z

# Rotate both the rim and the per-vertex missing-color masks, recanonicalizing
# the colors. A missing fourth color on a ternary rim is uniquely named.
def rot_table(h):
    dest=[0]*n
    for i,t in enumerate(T):
        r=t[h:]+t[:h]
        p=perm(r)
        j=ti[canon(r)]
        for q,pos in ids[i].items():
            v=sum(bit((a-h)%5,p[c]) for a,c in product(range(5),range(4))
                  if q&bit(a,c))
            dest[pos]=1<<ids[j][v]
    tab=[]
    for a in range(0,n,8):
        row=[0]
        for x in dest[a:a+8]:
            row += [v|x for v in row]
        tab.append(row)
    return tab
tabs=[rot_table(h) for h in range(1,5)]
def orbit(s):
    buf=s.to_bytes(n//8,'little')
    ans=[s]
    for tab in tabs:
        v=0
        for row,x in zip(tab,buf):
            v |= row[x]
        ans.append(v)
    return ans
assert orbit(base)==[base]*5

# Discarding supersets is exact for detecting an empty frontier: every
# transition is monotone. A fixed antichain bounds *all* same-alphabet words.
def run(name,alphabet,budget=50):
    start=monotonic()
    D={base:()}
    cache={}
    for d in range(20):
        cand=D.copy()
        for s,w in D.items():
            for k in alphabet:
                z=pred(k,s)
                if z==0:
                    print(name,'EMPTY strong suffix at depth',len(w)+1,
                          'outer-to-inner (shape,outer rotation)',((k,0),)+w,
                          flush=True)
                    return
                if z in cand:
                    continue
                orb=cache.get(z)
                if orb is None:
                    orb=cache[z]=orbit(z)
                for h,v in enumerate(orb):
                    cand.setdefault(v,((k,h),)+w)
            if monotonic()-start>budget:
                print(name,'budget at depth',d+1,'last complete antichain',
                      len(D),'smallest',min(s.bit_count() for s in D),flush=True)
                return
        keep={}
        for s in sorted(cand,key=int.bit_count):
            if not any((s&z)==z for z in keep):
                keep[s]=cand[s]
            if monotonic()-start>budget:
                print(name,'budget pruning depth',d+1,'input count',len(cand),
                      'last complete antichain',len(D),flush=True)
                return
        print(name,'depth',d+1,'candidates',len(cand),'minimal',len(keep),
              'sizes', (min(s.bit_count() for s in keep),
                        max(s.bit_count() for s in keep)),flush=True)
        if keep.keys()==D.keys():
            print(name,'FIXED size histogram',
                  sorted(Counter(s.bit_count() for s in keep).items()),flush=True)
            return
        D=keep

run('all25',K,80)
run('fan-width-at-most-2',[k for k in K if max(k)<=2],65)
run('narrow-and-balanced',[(0,0,1,0,4),(1,1,1,1,1)],45)
run('balanced',[(1,1,1,1,1)],20)
```
