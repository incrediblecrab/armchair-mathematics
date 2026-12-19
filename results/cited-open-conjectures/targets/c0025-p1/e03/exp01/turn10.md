```python
from itertools import product, combinations
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np
from sympy import Matrix

def add(x,y,t=1): return tuple(a+t*b for a,b in zip(x,y))
def sc(k,x): return tuple(k*a for a in x)
def dot(x,y): return sum(a*b for a,b in zip(x,y))
e=[tuple(int(i==j) for j in range(4)) for i in range(4)]
short=[sc(s,x) for x in e for s in (2,-2)]+list(product((1,-1),repeat=4))
roots=set(short)|{add(sc(s,e[i]),e[j],t) for i,j in combinations(range(4),2) for s,t in product((2,-2),repeat=2)}
a=[add(sc(2,e[1]),e[2],-2),add(sc(2,e[2]),e[3],-2),sc(2,e[3]),(1,-1,-1,-1)]
b=[add(sc(2,e[0]),e[1],-2),*a[:3]]
cor=[add(e[1],e[2],-1),add(e[2],e[3],-1),*a[2:]]
iv=Matrix(cor).T.inv()
coords={r:tuple(map(int,iv*Matrix(r))) for r in short}
Id=tuple(1<<j for j in range(26)); I=Id[:8]
def rt(r):
    M=list(Id)
    for i,s in enumerate(short):
        if s==sc(-1,r):
            M[i]^=sum((v%2)<<(24+j) for j,v in enumerate(coords[r][2:]))^(1<<short.index(r))
        else:
            p=sum(add(s,r,-j) in roots for j in (1,2))
            for k in (1,2):
                t=add(s,r,k)
                if t in roots and comb(p+k,k)%2: M[i]^=1<<short.index(t)
    for j,c in enumerate(cor[2:]):
        if (dot(r,c)//2)%2: M[24+j]^=1<<short.index(r)
    return tuple(M)
def image(M,x):
    y=0
    while x:
        b=x&-x; y^=M[b.bit_length()-1]; x^=b
    return y
def mul(A,B):return tuple(image(A,x) for x in B)
def mi(M):
    p={}
    for x,v in zip(M,Id):
        while x and x.bit_length() in p:
            a,b=p[x.bit_length()];x^=a;v^=b
        assert x
        p[x.bit_length()]=x,v
    def solve(x):
        v=0
        while x:
            a,b=p[x.bit_length()];x^=a;v^=b
        return v
    return tuple(solve(x) for x in Id[:len(M)])
def batch(M,X):
    y=np.zeros_like(X)
    for k in range(0,len(M),8):
        t=[0]
        for c in M[k:k+8]:t += [a^c for a in t]
        y ^= np.array(t,dtype=X.dtype)[(X>>k)&255]
    return y
gg=[rt(sc(s,r)) for r in a for s in (1,-1)]
hg=[rt(sc(s,r)) for r in b for s in (1,-1)]
def proj(M):return tuple(x&255 for x in M[:8])
def pair(x,y):return (x&(((y&85)<<1)|((y&170)>>1))).bit_count()%2
def trans(v):return tuple(z^(v if pair(z,v) else 0) for z in I)
hs=list(map(proj,hg))
i,v=next((i,v) for i,M in enumerate(hs) for v in range(1,256) if M==trans(v))
T={v:hg[i]};todo=[v]
for v in todo:
    for m,L in zip(hs,hg):
        w=image(m,v)
        if w not in T:T[w]=mul(L,mul(T[v],L));todo.append(w)
def lift(M):
    A=M;L=Id
    for i,b in enumerate(I):
        u=A[i]
        if u==b:continue
        if pair(u,b):seq=[u^b]
        else:
            c=next(c for c in range(256) if pair(u,c) and pair(b,c)
                   and all(not pair(c^u,z) for z in I[:i]))
            seq=[u^c,c^b]
        for v in seq:A=mul(trans(v),A);L=mul(L,T[v])
    assert A==I and proj(L)==M
    return L

layers=[np.array([1<<24],dtype=np.uint32)]
while True:
    X=layers[-1];Y=np.unique(np.concatenate([X]+[batch(M,X) for M in gg]))
    if len(Y)==len(X):break
    layers.append(Y)
assert len(X)==69888
def transporter(x):
    Q=Id
    for Z in reversed(layers[:-1]):
        def contains(x):
            j=int(np.searchsorted(Z,x));return j<len(Z) and int(Z[j])==x
        if contains(x):continue
        g=next(g for g in gg if contains(image(g,x)))
        x=image(g,x);Q=mul(Q,g)
    assert x==1<<24
    return Q

s=(2,3,8,12,32,48,64,128)
S=lift(s)
def intertwiners(t):
    # h is symplectic with t*h=h*s, specified by its columns.
    def generate(U):
        if len(U)==8:
            yield tuple(U);return
        for x in range(1,256):
            if any(pair(x,y) for y in U):continue
            y=image(t,x)
            if len(U)<6:
                if image(t,y)!=(x^y) or not pair(x,y):continue
                yield from generate(U+[x,y])
            elif x==y:
                for z in range(1,256):
                    if image(t,z)==z and pair(x,z) and not any(pair(z,y) for y in U):
                        yield tuple(U+[x,z])
    yield from generate([])
cs=sorted(intertwiners(s))
assert len(cs)==3888
cgens=[];sub={I}
for h in cs:
    if h in sub:continue
    cgens.append(h);q=[I];sub={I}
    for t in q:
        for j in cgens:
            w=mul(t,j)
            if w not in sub:sub.add(w);q.append(w)
assert len(sub)==3888
gens=list(map(lift,cgens))
F=X[batch(S,X)==X]
assert len(F)==12
for x in F:
    if x==1<<24:continue
    Q=transporter(int(x));s1=mul(mi(Q),mul(S,Q))
    h=next(intertwiners(proj(s1)))
    g=mul(Q,lift(h));assert mul(g,S)==mul(S,g) and image(g,1<<24)==int(x)
    gens.append(g)
print("Centralizer from orbit and stabilizer:",len(F),len(sub),len(F)*len(sub),flush=True)

cpp=r'''
#include <array>
#include <vector>
#include <map>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using U=uint32_t;using M=array<U,26>;
U act(const M&a,U x){U z=0;while(x){z^=a[__builtin_ctz(x)];x&=x-1;}return z;}
M mul(const M&a,const M&b){M r;for(int j=0;j<26;j++)r[j]=act(a,b[j]);return r;}
int main(){
 int k;cin>>k;vector<M> g(k),ig(k);
 for(int j=0;j<k;j++)for(M*m:{&g[j],&ig[j]})for(auto&x:*m)cin>>x;
 M I,S;for(int j=0;j<26;j++)I[j]=1<<j;
 for(auto&x:S)cin>>x;
 vector<U> F(12);for(auto&x:F)cin>>x;
 map<M,int> idx={{I,0}};vector<M> el={I};
 for(int i=0;i<(int)el.size();i++)for(auto&m:g){
  M t=mul(el[i],m);
  if(!idx.count(t)){idx[t]=el.size();el.push_back(t);}
 }
 assert(el.size()==46656);
 vector<bool> seen(el.size());int mass=0,absent=0;
 for(int i=0;i<(int)el.size();i++)if(!seen[i]){
   M m=el[i];int n=1;
   while(n<64 && m!=I){m=mul(m,m);n*=2;}
   if(m!=I)continue;
   vector<int> cl={i};seen[i]=true;
   for(int j=0;j<(int)cl.size();j++)for(int l=0;l<k;l++){
     int t=idx.at(mul(g[l],mul(el[cl[j]],ig[l])));
     if(!seen[t]){seen[t]=true;cl.push_back(t);}
   }
   m=mul(S,el[i]);int fix=0;for(U x:F)fix+=act(m,x)==x;
   mass+=cl.size();assert(46656%cl.size()==0);
   cout<<"order "<<3*n<<" centralizer "<<46656/cl.size()<<" fixed "<<fix;
   if(!fix){
     absent++;cout<<" unipotent-factor columns in hex:";
     for(U x:el[i])cout<<" "<<hex<<x;cout<<dec;
   }
   cout<<"\n";
 }
 cout<<"unipotent mass "<<mass<<" missing classes "<<absent<<"\n";assert(mass==4096);
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/"c.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(p/"c.cpp"),"-o",str(p/"c")],check=True)
    data=[len(gens)]+[v for g in gens for m in (g,mi(g)) for v in m]+list(S)+list(F)
    q=subprocess.run([str(p/"c")],input=" ".join(map(str,data)),text=True,capture_output=True,timeout=140,check=True)
    print(q.stdout)
```
