```python
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import base64, ctypes as C, subprocess
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

N = 495766656000
I = np.arange(276, dtype=np.uint16)
code = [0]
for j in range(12):
    code += [x ^ (0xae3 << j) for x in code]
blocks = sorted(x for x in code if x.bit_count() == 7)
P = np.array([[1-2*((x>>i)&1) for i in range(23)] for x in blocks], dtype=np.int16)
Q = np.ones((276,276), dtype=np.int16)
Q[:23,23:], Q[23:,:23], Q[23:,23:] = P.T, P, (P@P.T-3)//4
np.fill_diagonal(Q,5)
def extend(b):
    b = np.array(b)
    v = np.sign(Q[b[0],b])[:,None] * Q[b]
    tab = {tuple(x*np.sign(x[0])):j for j,x in enumerate(v.T)}
    assert len(tab)==276
    return [tab[tuple(x*np.sign(x[0]))] for x in Q[:23].T]
GS = np.array([extend(b) for b in (
    [(i+1)%23 for i in range(23)], [2*i%23 for i in range(23)],
    [0,1,3,18,21,4,12,11,14,17,7,10,22,13,15,8,16,19,2,9,20,5,6],
    [23,0,180,26,258,35,27,47,242,52,128,45,269,44,189,91,184,141,225,82,168,218,253]
)],dtype=np.uint16)
letters = dict(zip("abcd",GS))
letters.update({k.upper():np.argsort(v).astype(np.uint16) for k,v in list(letters.items())})
def word(w):
    a=I
    for ch in w:a=a[letters[ch]]
    return a
def powp(a,k):
    b=I
    while k:
        if k&1:b=b[a]
        a=a[a];k//=2
    return b
def shape(a):
    s=set(range(276));out=[]
    while s:
        v=next(iter(s));k=0
        while v in s:s.remove(v);v=int(a[v]);k+=1
        out.append(k)
    return tuple(sorted(out))
rows = """
30 bdcadbbbaccddcaadcbadadd 1
24 cabdacbacadabbabdaa 1
24 acdbaccabdbcbcccbbcadbdabadbda 1
23 bccdababcabbbabadccaa 1
23 bacadda 1
22 ccbbccbcdc 1
22 abcdcdabadccdaabccbdcabaaaaca 1
21 cadabcdcbddbbbbaaadacdadbcadaa 1
20 dbadddcdabbaaabbbacca 1
20 cccdaaac 1
18 abcada 1
15 ccddbdbbbcabbc 1
30 ccbabddbdacbbbbdccdaad 1
14 adbdbbadcbacaadcbbadbbbbbbdda 1
36 bcddbbcbbbdcacaba 1
144 cabbbdcadcdaaacbbccaad 1
48 acdbaccabdbcbcccbbcadbdabadbda 2
22 dbaaaadabdaa 1
22 ddcdbdabbabdcccbccddccaa 1
60 dbadddcdabbaaabbbacca 2
20 daddcaaddddbdbdaba 1
81 ccbcbaaaacbaccddcdcdccaabaadcab 1
162 abcada 2
192 cabdacbacadabbabdaa 3
192 acdbaccabdbcbcccbbcadbdabadbda 3
32 cdcbdbadd 1
42 cadabcdcbddbbbbaaadacdadbcadaa 3
216 bcddbbcbbbdcacaba 2
1296 abcada 3
4320 acdbaccabdbcbcccbbcadbdabadbda 4
108 acbaddbdacdcadbcccbaccddda 1
72 cbadbacbbbbcbacbabcb 1
300 ccddbdbbbcabbc 3
1500 ccbabddbdacbbbbdccdaad 3
23040 dbadddcdabbaaabbbacca 5
1536 acdbaccabdbcbcccbbcadbdabadbda 6
29160 ccddbdbbbcabbc 5
349920 acdbaccabdbcbcccbbcadbdabadbda 8
4536 cadabcdcbddbbbbaaadacdadbcadaa 7
2903040 acdbaccabdbcbcccbbcadbdabadbda 12
190080 daddcaaddddbdbdaba 5
495766656000 a 23
"""
Z=[];R=[]
for row in rows.strip().splitlines():
    z,w,k=row.split()
    Z.append(int(z));R.append(powp(word(w),int(k)))
R=np.array(R)
assert sum(N//z for z in Z)==N

# Get short Schreier words from a small part of the orbit of the 126-set.
# The subgroup order and the full orbit length are verified separately.
seed=int.from_bytes(base64.b64decode("tlC+UHRoMUvlvIygJLnKUiPjkEw5a6vCGFJ2BdD2IWMrhw0="),"little")
assert seed.bit_count()==126
def tables(p):
    t=[]
    for i in range(35):
        row=[0]*256
        for b in range(1,256):
            v=b&-b;j=8*i+v.bit_length()-1
            row[b]=row[b^v]|((1<<int(p[j])) if j<276 else 0)
        t.append(row)
    return t
def image(x,t):
    return sum(row[b] for row,b in zip(t,x.to_bytes(35,"little")))
def reduceword(w):
    s=[]
    for ch in w:
        if s and s[-1]==ch.swapcase():s.pop()
        else:s.append(ch)
    return "".join(s)
idx=655776;hsize=N//idx
tabs=[tables(g) for g in GS]
path={seed:""};fifo=[seed];old=set()
H=PermutationGroup([Permutation(I.tolist())]);hw=[]
for x in fifo:
    for ch,t in zip("abcd",tabs):
        y=image(x,t)
        if y not in path:
            path[y]=ch+path[x];fifo.append(y)
            continue
        w=reduceword(path[y][::-1].swapcase()+ch+path[x])
        if not w or w in old:continue
        old.add(w);a=word(w)
        assert image(seed,tables(a))==seed
        p=Permutation(a.tolist())
        if not H.contains(p):
            hw.append(w);H=PermutationGroup([Permutation(word(z).tolist()) for z in hw])
            if H.order()==hsize:break
    if H.order()==hsize:break
assert H.order()==756000
print("126-set stabilizer words:",hw,flush=True)
HG=np.array([word(w) for w in hw],dtype=np.uint16)
del path,fifo

cpp=r'''
#include <array>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <cstdint>
#include <numeric>
using namespace std;
using P=array<uint16_t,276>;
using S=array<uint64_t,5>;
using B=array<uint16_t,23>;
template<class T> struct Hash{
 size_t operator()(const T&v)const{uint64_t h=1469598103934665603ull;
 for(auto x:v)h=(h^x)*1099511628211ull;return h;}};
extern "C" int cosets(const P*gs,const S*seed,int lim,const P*reps,int nr,int*out){
 static S tab[4][35][256];
 for(int s=0;s<4;s++)for(int j=0;j<35;j++)for(int b=1;b<256;b++){
  int i=8*j+__builtin_ctz((unsigned)b);
  tab[s][j][b]=tab[s][j][b&(b-1)];
  if(i<276){int k=gs[s][i];tab[s][j][b][k/64]|=1ull<<(k%64);}
 }
 vector<S>v{*seed};v.reserve(lim);
 unordered_map<S,int,Hash<S>>seen;seen.reserve(lim);seen.emplace(*seed,0);
 for(size_t i=0;i<v.size();i++)for(int s=0;s<4;s++){
  S w{};for(int j=0;j<35;j++){const S&t=tab[s][j][(v[i][j/8]>>(8*(j%8)))&255];
   for(int k=0;k<5;k++)w[k]|=t[k];}
  if(seen.emplace(w,v.size()).second)v.push_back(w);
  if(v.size()>size_t(lim))return -1;
 }
 for(int r=0;r<nr;r++){
  vector<pair<int,int>> eq;for(int j=0;j<276;j++)if(reps[r][j]!=j)eq.emplace_back(j,reps[r][j]);
  int count=0;if(eq.empty()){out[r]=v.size();continue;}
  for(const S&w:v){bool ok=true;for(auto [a,b]:eq)
   if(((w[a/64]>>(a%64))^(w[b/64]>>(b%64)))&1){ok=false;break;}
   count+=ok;}
  out[r]=count;
 }
 return v.size();
}
extern "C" int classes(const P*gs,int k,int n,P*out,int*sizes,int cap){
 vector<vector<int>>L(k,vector<int>(n)),right(k,vector<int>(n));
 vector<int>par(n),edge(n),ds(n);iota(ds.begin(),ds.end(),0);
 B base; iota(base.begin(),base.end(),0);
 vector<B>v{base};v.reserve(n);
 unordered_map<B,int,Hash<B>>m;m.reserve(n);m.emplace(base,0);
 for(int i=0;i<(int)v.size();i++)for(int j=0;j<k;j++){
  B q;for(int t=0;t<23;t++)q[t]=gs[j][v[i][t]];
  auto [it,ok]=m.emplace(q,v.size());
  if(ok){int u=v.size();if(u==n)return -1;par[u]=i;edge[u]=j;v.push_back(q);}
  L[j][i]=it->second;
 }
 if(int(v.size())!=n)return -2;
 auto root=[&](int i){while(i!=ds[i]){ds[i]=ds[ds[i]];i=ds[i];}return i;};
 for(int j=0;j<k;j++){
  right[j][0]=L[j][0];
  for(int i=1;i<n;i++)right[j][i]=L[edge[i]][right[j][par[i]]];
  // g*x and x*g are conjugate by g; these edges generate precisely
  // conjugacy under the subgroup generators.
  for(int i=0;i<n;i++){int a=root(L[j][i]),b=root(right[j][i]);if(a!=b)ds[a]=b;}
 }
 vector<int>num(n,-1);int nr=0;
 for(int i=0;i<n;i++){
  int j=root(i);
  if(num[j]<0){
   if(nr==cap)return -3;num[j]=nr++;sizes[num[j]]=0;
   P p;iota(p.begin(),p.end(),0);
   vector<int>seq;for(int x=i;x;x=par[x])seq.push_back(edge[x]);
   for(auto it=seq.rbegin();it!=seq.rend();it++)for(auto&u:p)u=gs[*it][u];
   out[num[j]]=p;
  }
  sizes[num[j]]++;
 }
 return nr;
}
'''
with TemporaryDirectory() as td:
    path=Path(td)
    (path/"count.cpp").write_text(cpp)
    subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(path/"count.cpp"),
                    "-o",str(path/"count.so")],check=True)
    lib=C.CDLL(str(path/"count.so"));ptr=C.c_void_p
    lib.cosets.argtypes=[ptr,ptr,C.c_int,ptr,C.c_int,ptr];lib.cosets.restype=C.c_int
    lib.classes.argtypes=[ptr,C.c_int,C.c_int,ptr,ptr,C.c_int];lib.classes.restype=C.c_int
    s=np.array([(seed>>(64*i))&((1<<64)-1) for i in range(5)],dtype=np.uint64)
    F=np.zeros(42,dtype=np.int32)
    assert lib.cosets(GS.ctypes.data,s.ctypes.data,idx,R.ctypes.data,len(R),F.ctypes.data)==idx
    reps=np.empty((128,276),dtype=np.uint16);sz=np.empty(128,dtype=np.int32)
    nr=lib.classes(HG.ctypes.data,len(HG),hsize,reps.ctypes.data,sz.ctypes.data,128)
    assert 0<nr<=128 and int(sz[:nr].sum())==hsize
    hist=Counter()
    for a,c in zip(reps[:nr],sz[:nr]):
        assert hsize%int(c)==0
        hist[shape(a)]+=int(c)
    projected=Counter()
    for a,z,f in zip(R,Z,F):
        m,r=divmod(hsize*int(f),z);assert not r
        projected[shape(a)]+=m
    assert hist==projected
    assert sum(N//z*int(f) for z,f in zip(Z,F))==N and F[-1]==idx
    omitted=[j+1 for j,f in enumerate(F) if f==0]
    D=sum(N//Z[j-1] for j in omitted)
    print("U3(5):S3 index",idx,"H-classes",nr,"H-class sum",int(sz[:nr].sum()),
          "omitted",omitted,"D",D,"delta",Fraction(D,N),"gap",325*D-89*N,flush=True)

# Order-only lower certificates, independent of any proposed maximal list.
from math import lcm
orders=[lcm(*shape(a)) for a in R]
for forbidden in [(7,11,23),(11,23),(7,23),(23,)]:
    ids=[j for j,o in enumerate(orders) if any(o%p==0 for p in forbidden)]
    D=sum(N//Z[j] for j in ids)
    print("If |H| is coprime to",forbidden,"forced omitted classes",
          [j+1 for j in ids],"lower bound",Fraction(D,N),flush=True)
```
