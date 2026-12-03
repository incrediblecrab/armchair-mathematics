```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import base64, gzip, hashlib

# Independently replay the two new minimum-domain strategies with direct
# P8 tests. Print their moves and path covers, rather than only their hashes.
packed = {
    175: ("2bdc4b18f4637ff8e6659689d70ba1a9a1c0bdd5abfd7e8605fee8bebbc7105d",
          "ABzY8000000t0jQ@eg)&Q7|+&RY=ar&rD7&Rxr}HP)JYA1+q*O40H^2jC723Osx$Kb?qQL6CG29lF9;*N<$+9D>D-XBO?<FAk76dMHeK-6`)|GfKY5`q+qCH0W<~30ZJJHd0@7Vg@TEpfh9;KSfP#?!~~#e<eLBh7}yT<(EtDd"),
    254: ("7932baea95f5f16b1f5df1c84e713685f70207708a7ee74dd95642cdb398e116",
          "ABzY8000000t2;<F%H5o3`O^z!Uu4L?Ko)*5(}^)fy4<=g@B;~2^MaToiK!rg(-e{{<c@!-C?r^i3;Q8b{$U-keR^wIC%wxjDi8<g1KFKJ)mNQ=j-mCh2}{uO=@prQ(FIP_7K3EtrZ90GRGmAstA<HJodIik=ZO8I`oD`Q|U#PtgCROf*+gL+bMrs{}m1?LWfj`3v@Z``sdr<X6Uvohyefq")
}
pairs = tuple(combinations(range(5), 2))
def bits(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s^=b
def mask(v):
    s=0
    for i in v:s|=1<<i
    return s
def seed(m):
    A=[0]*12
    for x,y in ([(i,i+1) for i in range(6)]+[(i,i+7) for i in range(5)]
                +[(6,i+7) for i in range(5)]
                +[(7+x,7+y) for j,(x,y) in enumerate(pairs) if m>>j&1]):
        A[x]|=1<<y; A[y]|=1<<x
    return tuple(A)
def ext(A,t):
    return tuple(a|(((t>>i)&1)<<len(A)) for i,a in enumerate(A))+(t,)
def paths(A):
    def dfs(p,avail):
        if len(p)==8:
            if p[0]<p[-1]:yield p
            return
        a=A[p[-1]]
        for x in bits(avail&a):yield from dfs(p+(x,),avail&~a)
    for i in range(len(A)):yield from dfs((i,),((1<<len(A))-1)^(1<<i))
def induced(A,p):
    return len(p)==len(set(p))==8 and all(bool(A[p[i]]>>p[j]&1)==(j==i+1)
              for i in range(8) for j in range(i+1,8))
def csv(s):return tuple(map(int,s.split(",")))
req=[(tuple(range(5)),6)]+[(tuple(h for h in range(6) if h!=i),7+i) for i in range(5)]

def certify(A,c,r,mv):
    n=len(A)
    assert c==tuple(sorted(c)) and len(c)==len(mv)==5
    assert all(x==y or A[x]>>y&1 for x,y in zip(c,mv))
    assert next(paths(A),None) is None
    if r<n:
        assert all(r!=x and not A[r]>>x&1 for x in c)
        B=A;adj=A[r]|1<<r
    else:
        assert not (r-n)&mask(c)
        B=ext(A,r-n);adj=r-n
        assert next(paths(B),None) is None
    V=mask(mv);guard=V
    for x in mv:guard|=A[x]
    kids=list(bits(adj&~guard))
    raw=[u for u in range(1<<n) if not u&V and (r>=n or u>>r&1)]
    covers={};bad=0;hosts=[]
    for i,u in enumerate(raw):
        host=ext(B,u if r<n else u|(1<<n))
        hosts.append(host)
        if r>=n and r-n==u:
            kids.append(n+u)
            continue
        found=False
        for p in paths(host):
            assert induced(host,p)
            covers[p]=covers.get(p,0)|(1<<i);found=True
        if found:bad|=1<<i
        else:kids.append(n+u)
    left=bad;blockers=[]
    while left:
        p=min(covers,key=lambda p:(-(covers[p]&left).bit_count(),p))
        assert covers[p]&left
        blockers.append(p);left&=~covers[p]
    assert all(bool(bad>>i&1)==any(induced(H,p) for p in blockers)
               for i,H in enumerate(hosts)
               if not (r>=n and raw[i]==r-n))
    return sorted(kids),len(raw),bad.bit_count(),["".join(format(i,"x") for i in p) for p in blockers]

for m,(digest,s) in packed.items():
    data=gzip.decompress(base64.b85decode(s))
    assert hashlib.sha256(data).hexdigest()==digest
    lines=data.decode().splitlines();header=lines[0].split()
    before,after=header[6].split("->");C,r=before.split(";")
    C,r,M=csv(C),int(r),csv(after);A=seed(m)
    kinds=sorted(int(v.split(":")[0]) for v in header[8:])
    k,raw,rej,p=certify(A,C,r,M)
    assert (C,r) in req and k==[12+t for t in kinds]
    print("MASK",m,"root",C,r,"->",M,"raw/rejected",raw,rej,"types",kinds,"P8 cover",*p)
    D=tuple(sorted(M));branch={}
    for line in lines[1:]:
        if not line.startswith("P "):
            t=int(line.split("-")[1]);branch[t]=[]
        else:
            _,j,c,v,mv=line.split()
            branch[t].append((int(j),csv(c),int(v),csv(mv)))
    assert set(branch)==set(kinds)
    for t,rows in branch.items():
        rank={(c,r):j for j,c,r,mv in rows}
        assert (rows[0][1],rows[0][2]) in set(req)|{(D,12)}
        for j,c,v,mv in rows:
            k,raw,rej,p=certify(ext(A,t),c,v,mv);d=tuple(sorted(mv))
            assert all((d,x) in rank and rank[d,x]<j for x in k)
            print(" ",t,"rank",j,"state",c,v,"move",mv,"safe children",k,
                  "raw/rejected",raw,rej,"P8 cover",*p)

def orbit(m):
    A=seed(m);w=(6,11,10,9,8,7)
    if not all(A[7]>>i&1 for i in w[:-1]):return (m,)
    h=sum(1<<j for j,(x,y) in enumerate(pairs) if A[w[x]]>>w[y]&1)
    # Verify the actual relabelling, including all six required states.
    f=(5,4,3,2,1,0,7,6,11,10,9,8)
    B=seed(h)
    assert all(bool(A[i]>>j&1)==bool(B[f[i]]>>f[j]&1)
               for i,j in combinations(range(12),2))
    assert {(tuple(sorted(f[i] for i in c)),f[r]) for c,r in req}==set(req)
    return tuple(sorted({m,h}))

plain=set(map(int,"15 31 63 79 95 110 111 126 127 191 238 239 255 328 329 333 335 351 364 365 366 367 380 382 383 397 461 463 492 493 494 495 508 510 511 523 527 543 586 587 591 603 607 622 623 635 638 639 777 779 781 783 831 840 841 842 843 845 847 856 858 859 863 876 877 878 879 891 892 894 895 905 909 911 959 968 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023".split()))
combined=set(map(int,"63 126 127 191 255 364 365 366 367 380 382 383 397 461 492 493 494 495 508 510 511 607 622 638 639 781 783 841 843 845 847 858 859 863 876 877 878 879 891 892 894 895 905 909 911 969 973 975 1001 1004 1005 1006 1007 1020 1022 1023".split()))
ac={5,7,11,15,23,59,71,87,133,135,143,263,391,538,792,794}
assert combined<=plain
for name,S in [("plain only",plain),("plain + root AC",plain-ac),("combined",combined)]:
    O={orbit(m) for m in S}
    assert set().union(*map(set,O))==S
    print(name,"remaining labels/reps",len(S),len(O),"orbits by size",dict(Counter(map(len,O))))
print("Marked orbits:",{m:orbit(m) for m in (175,254,267,399,571)})
print("Combined unresolved representatives:",sorted({min(orbit(m)) for m in combined}))
```
