```python
from itertools import combinations
from functools import lru_cache
from collections import Counter

B = tuple(x | 1<<i for i,x in enumerate((164,305,168,338,329,196,148,38,11)))
I = range(9)
F = 511
BT = tuple(sum(((x>>j)&1)<<i for i,x in enumerate(B)) for j in I)
pc = int.bit_count
triples = list(combinations(I,3))

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def unions(a):
    d = [0]*(1<<len(a))
    for s in range(1,len(d)):
        h = s & -s
        d[s] = d[s^h] | a[h.bit_length()-1]
    return d

@lru_cache(maxsize=200000)
def fill(rl,rh,cl,ch,t):
    if not 0<=t<=min(sum(rl),sum(cl)):
        return False
    if not rl:
        cs = cl+ch
        return t==0 and sum(rh)==sum(cs) and all(
            sum(rh[:k])<=sum(min(k,c) for c in cs) for k in range(1,len(rh)+1))
    r = rl[0]
    for x in range(max(0,r-sum(c>0 for c in ch)),min(r,t,sum(c>0 for c in cl))+1):
        a = tuple(sorted((v-(j<x) for j,v in enumerate(cl)),reverse=True))
        b = tuple(sorted((v-(j<r-x) for j,v in enumerate(ch)),reverse=True))
        if fill(rl[1:],rh,a,b,t-x):
            return True
    return False

@lru_cache(maxsize=50000)
def sat6(opts):
    if not opts:
        return True
    return any(sat6(tuple(sorted((o & ~(1<<j) for o in opts[1:]),key=pc)))
               for j in bits(opts[0]))

# In a 3-expanding 15x15 matrix, tight column shores marking different
# entries of a row of degree >=5 are disjoint. Their union misses at least
# three neighbors of the row, so has size <=12. If they intersect, apply
# expansion to union and intersection: the row belongs to both neighbor
# sets but not the neighborhood of the intersection, a contradiction.
# Dually this holds for row shores at a high column. This proof works
# before choosing the diagonal, including for marked mixed entries.
def half(seed,exc):
    result = []
    for deleted in triples:
        A = [x for i,x in enumerate(seed) if i not in deleted]
        At = [sum(((x>>j)&1)<<i for i,x in enumerate(A)) for j in I]
        deg = list(map(pc,At))
        UA,UZ = unions(A),unions(At)
        ti,zl = {},{}
        for s in range(1,64):
            u = UA[s]
            if pc(u)!=pc(s)+3:
                continue
            for i in bits(s):
                for j in bits(A[i] & ~UA[s^(1<<i)]):
                    e=i,j
                    ti[e]=ti.get(e,0)|s
                    zl[e]=zl.get(e,0)|(F^u)|(1<<j)
        # Every internal witness has a complementary column shore
        # containing all six right columns. Store the union of *all*
        # its left portions, since any canonical witness may be used.
        high = [i for i in range(6) if pc(A[i])==5]
        hi_conflict = any(sum((i,j) in ti for j in bits(A[i]))>1 for i in high)
        row_used = [0]*6
        col_used = [0]*9
        col_conflict = 0
        for (i,j),s in ti.items():
            row_used[i] |= zl[i,j]
            if col_used[j]&s:
                col_conflict |= 1<<j
            col_used[j] |= s
        bank = {}
        for i in high:
            for j in bits(A[i]):
                if (i,j) in ti:
                    continue
                choices=[]
                for w in range(512):
                    if w & A[i] != 1<<j or w & row_used[i]:
                        continue
                    st = (63^UZ[w]) | (1<<i)
                    if st & col_used[j]:
                        continue
                    t = pc(w)+3-pc(UZ[w])
                    if 0<=t<=9:
                        choices.append((w,st,9-t,tuple(bits(w))))
                bank[i,j]=choices
        by = {}
        for nlow in (range(2,6) if exc else range(1,5)):
            opts=Counter()
            for L in combinations(I,nlow):
                lm=sum(1<<j for j in L)
                if hi_conflict or col_conflict & ~lm:
                    continue
                ll=sum(pc(x&lm) for x in A if pc(x)==4)
                if ll>5 or not sat6(tuple(sorted(
                        (x & ((F^lm) if pc(x)==4 else lm) for x in A),key=pc))):
                    continue
                demand=[(i,j) for i in high for j in bits(A[i]&~lm) if (i,j) not in ti]
                for e in (list(bits(F^lm)) if exc else [None]):
                    c=tuple(5-int(lm>>j&1)+int(e==j)-deg[j] for j in I)
                    if min(c)<0:
                        continue
                    dom=[]
                    for i,j in demand:
                        items=[]
                        for w,st,nb,J in bank[i,j]:
                            t=9-nb
                            if max(c[q] for q in J)<=t<=sum(c[q] for q in J):
                                items.append((w,st,nb))
                        if not items:
                            break
                        dom.append((i,j,items))
                    else:
                        dom.sort(key=lambda x:len(x[2]))
                        rows=[0]*6
                        cols=[0]*9
                        # C-neighbors of column j cannot occur in the
                        # bottom row shore of any fixed U entry into j.
                        cap=[9-v for v in c]
                        def pack(k):
                            if k==len(dom):
                                return True
                            i,j,items=dom[k]
                            for w,st,nb in items:
                                if w&rows[i] or st&cols[j] or nb>cap[j]:
                                    continue
                                rows[i]^=w
                                cols[j]^=st
                                cap[j]-=nb
                                ok=pack(k+1)
                                rows[i]^=w
                                cols[j]^=st
                                cap[j]+=nb
                                if ok:
                                    return True
                            return False
                        if pack(0):
                            key=(ll,tuple(sorted((c[q] for q in L),reverse=True)),
                                 tuple(sorted((c[q] for q in bits(F^lm)),reverse=True)))
                            opts[key]+=1
            by[nlow]=opts
        result.append((6-len(high),by))
    return result

U,V=half(B,True),half(BT,False)
pairs=Counter()
labelings=Counter()
first=[]
for i,(a,us) in enumerate(U):
    for j,(b,vs) in enumerate(V):
        count=0
        for (f,cl,ch),x in us[8-b].items():
            for (g,rl,rh),y in vs[7-a].items():
                if fill(rl,rh,cl,ch,5-f-g):
                    count+=x*y
        if count:
            pairs[a,b]+=1
            labelings[a,b]+=count
            if len(first)<12:
                first.append((triples[i],triples[j],count))
print("after joint same-end shore packing: deletion pairs, colored pairs",
      sum(pairs.values()),sum(labelings.values()))
print("by retained low counts:",[(k,pairs[k],labelings[k]) for k in sorted(pairs)])
print("first deletion choices, colored pairs:",first)
```
