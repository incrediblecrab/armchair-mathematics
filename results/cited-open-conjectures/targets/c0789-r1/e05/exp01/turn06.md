```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache

shorts = [
    (5,32,0,36,192,0,0), (5,32,0,66,192,0,0),
    (5,32,24,36,0,0,0), (5,32,24,66,0,0,0),
    (33,2,0,12,160,0,0), (33,2,0,192,160,0,0),
    (33,2,20,12,0,0,0), (33,2,20,192,0,0,0),
]

def ones(x):
    while x:
        a = x & -x
        yield a.bit_length()-1
        x ^= a

def rot(x,t,n):
    t %= n
    return ((x<<t)|(x>>(n-t))) & ((1<<n)-1)

def factor(M,D,t):
    return sum(rot(m,t,16)<<(16*i) for i,m in enumerate(M)) | (rot(D,t,8)<<112)

pencil = [1<<120 for _ in range(16)]
for e in range(120):
    k,a = divmod(e,16)
    for v in (a,(a+k+1)%16):
        pencil[v] |= 1<<e

def base(M,f):
    return pencil+[65535<<(16*(f-1))]+[factor([257*m for m in M],17,t) for t in range(8)]

def raw_signable(rows):
    piv = {}
    for i,R in enumerate(rows):
        for j in range(i):
            c = R & rows[j]
            assert c.bit_count()==2
            q = 1 | (c<<(1+121*i)) | (c<<(1+121*j))
            while q>1 and q.bit_length() in piv:
                q ^= piv[q.bit_length()]
            if q==1: return False
            if q: piv[q.bit_length()]=q
    return True

# Independent short-seed generator: the nondiameter graph modulo 8 is
# a path from 0 to 4, plus disjoint cycles (including double edges).
@lru_cache(None)
def cycles(U):
    if not U: return [()]
    a=U[0]
    out=[]
    for n in range(2,len(U)+1):
        for p in permutations(U[1:],n-1):
            if n>2 and p[0]>p[-1]: continue
            c=(a,)+p
            es=tuple(zip(c,c[1:]+(a,)))
            for r in cycles(tuple(v for v in U if v not in c)):
                out.append(es+r)
    return out

def shortgen():
    inner=(1,2,3,5,6,7)
    for n in range(7):
        for p in permutations(inner,n):
            path=(0,)+p+(4,)
            for ce in cycles(tuple(v for v in inner if v not in p)):
                mult=Counter(tuple(sorted(e)) for e in tuple(zip(path,path[1:]))+ce)
                masks=[0]
                for (a,b),c in mult.items():
                    d=b-a
                    x,y=1<<(8*(d-1)+a),1<<(8*(7-d)+b)
                    if c==2:
                        masks=[m|x|y for m in masks]
                    else:
                        assert c==1
                        masks=[m|z for m in masks for z in (x,y)]
                yield from masks

perms={}
for u,t in product(range(1,16,2),(0,4)):
    perm=[]
    for e in range(56):
        k,a=divmod(e,8)
        x,y=(u*a+t)%16,(u*(a+k+1)+t)%16
        d=(y-x)%16
        if d>8: x,d=y,16-d
        perm.append(1<<(8*(d-1)+x%8))
    assert len(set(perm))==56
    perms[u,t]=perm

def equiv(m,f):
    bits=list(ones(m))
    return {(sum(p[e] for e in bits),min(u*f%16,-u*f%16)) for (u,t),p in perms.items()}

def key(m,f):
    return min(equiv(m,f))

def packed(S):
    return int.from_bytes(bytes(S),'little')

expected={key(packed(S),2) for S in shorts}
seen,actual=set(),set()
counts=Counter()
unit=packed([1]*7)
for m in shortgen():
    counts['degree']+=1
    for t in (1,2,3,4):
        lo=(1<<t)-1
        moved=((m<<t)&((255-lo)*unit)) | ((m>>(8-t))&(lo*unit))
        if (m&moved).bit_count()!=int(t!=4): break
    else:
        counts['self']+=1
        S=m.to_bytes(7,'little')
        for f,v in enumerate(S,1):
            if v.bit_count()!=1: continue
            counts['marked']+=1
            if (m,f) in seen: continue
            orbit=equiv(m,f)
            seen.update(orbit)
            counts['classes']+=1
            if raw_signable(base(S,f)):
                actual.add(min(orbit))
                counts['raw-signable']+=1
assert actual==expected and len(actual)==8
assert len(seen)==counts['marked']
print("Independent path/cycle enumeration and ungauged rectangle census:",dict(counts),flush=True)

# Look for a human-checkable Table 2 obstruction in the 14 extensions
# that passed the column-pair multiplicity test.
hard = {
 1:[(10306,48,513,32768,0,800,9216),(10306,48,1026,32768,0,800,4608)],
 4:[(32776,96,16896,8192,9408,16424,0)],
 5:[(0,32784,1536,32768,209,8450,18432),(0,32784,3072,32768,209,4232,16386)],
 6:[(8208,33792,0,2,68,8264,912),(8208,32772,0,512,1088,104,4227)],
 7:[(0,144,14338,128,258,36872,16392),(0,32784,6688,128,8208,8195,16392),
    (0,32784,6688,128,16416,8195,8196),(0,144,14338,128,16416,36872,66)],
 8:[(0,144,14338,8,258,4640,16392),(0,144,12298,2048,4128,392,18432),
    (0,144,14338,8,16416,4640,66)]
}

def find_C1(rows):
    lines=defaultdict(list)
    for i,R in enumerate(rows):
        for xy in combinations(ones(R),2):
            lines[xy].append(i)
    assert max(map(len,lines.values()))<=2
    nb=defaultdict(set)
    for (x,y),rs in lines.items():
        if len(rs)==2: nb[x].add(y)
    for x in sorted(nb):
        for y in sorted(nb[x]):
            for z in sorted(nb[x]&nb[y]):
                pairs=[lines[x,y],lines[x,z],lines[y,z]]
                if len({i for pair in pairs for i in pair})!=6: continue
                for b,c in product(range(2),repeat=2):
                    I,J=zip(*[(p[k],p[1-k]) for p,k in zip(pairs,(0,b,c))])
                    a=rows[I[0]]&rows[I[1]]&rows[I[2]]
                    bmask=rows[J[0]]&rows[J[1]]&rows[J[2]]
                    if a and bmask:
                        A,B=next(ones(a)),next(ones(bmask))
                        assert len({x,y,z,A,B})==5
                        cols=sum(1<<p for p in (x,y,z,A,B))
                        sub=[R&cols for R in [rows[i] for i in I+J]]
                        # This nine-rectangle parity contradiction is C1.
                        eq=[]
                        for i,j in combinations(range(6),2):
                            v=sub[i]&sub[j]
                            if v.bit_count()==2: eq.append((i,j,v))
                        acc=[0]*6
                        for i,j,v in eq: acc[i]^=v; acc[j]^=v
                        assert len(eq)==9 and acc==[0]*6
                        return ((x,y,z,A,B),I,J)
    return None

tot=Counter()
sample={}
for idx,ms in hard.items():
    for M in ms:
        rows=base(shorts[idx-1],2)+[factor(M,5,t) for t in range(16)]
        assert not raw_signable(rows)
        tr=[sum(((R>>e)&1)<<i for i,R in enumerate(rows)) for e in range(121)]
        for label,rs in [('C1',rows),('dual C1',tr)]:
            obj=find_C1(rs)
            if obj:
                tot[label]+=1
                sample.setdefault(label,(idx,M,obj))
                break
        else: tot['neither']+=1
print("Among the 14 column-pair-valid extensions (testing primal first):",dict(tot))
print("Explicit nine-rectangle witnesses, (class,full masks,(base triple and two extra points,first three rows,last three rows)):",sample)
```
