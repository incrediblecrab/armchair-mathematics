```python
# The eight UNSAT probes in turn 7 used only minimal indicator signatures.
# Symmetrize those moves by sign, enumerate ALL pairs in that basis, and
# screen their three-vertex minimum slacks without bounding any partition.
import os, shutil, subprocess, tempfile
import numpy as np
from itertools import permutations
from collections import Counter

nodes=[(i,j) for j in range(8) for i in range(j+1)]
idx={v:k for k,v in enumerate(nodes)}
inside=[(i,j) for i,j in nodes if 0<i<j<7]
I=[idx[v] for v in inside]
R=[]
for j in range(7):
    for i in range(j):
        R.append(tuple(idx[v] for v in ((i,j),(i+1,j+1),(i+1,j),(i,j+1))))
    for i in range(1,j+1):
        R.append(tuple(idx[v] for v in ((i,j),(i-1,j),(i-1,j-1),(i,j+1))))
        R.append(tuple(idx[v] for v in ((i,j),(i,j+1),(i-1,j),(i+1,j+1))))
F=np.zeros((63,36),dtype=np.int8)
for r,(a,b,c,d) in enumerate(R):
    F[r,[a,b]]=1;F[r,[c,d]]=-1
D=F[:,I]
N=1<<15
B=((np.arange(N)[:,None]>>np.arange(15))&1).astype(np.int8)
W=np.vstack((B,-B))
DW=W@D.T
def pack(a):
    return np.packbits(np.pad(a,((0,0),(0,1))),axis=1,bitorder="little").copy().view("<u8").ravel()
neg1,neg2=pack(DW<=-1),pack(DW<=-2)
covered=np.zeros(2*N,dtype=bool);covered[[0,N]]=True
mins=[]
for i in np.argsort(np.maximum(0,-DW).sum(axis=1),kind="stable"):
    if not covered[i]:
        mins.append(int(i))
        covered|=((neg1&neg1[i])==neg1[i])&((neg2&neg2[i])==neg2[i])
assert len(mins)==4101
K=sorted(set(mins)|{i^N for i in mins})
print("signed neighbor basis",len(K),"unordered pairs before collinearity/symmetry",
      len(K)*(len(K)-1)//2,flush=True)
TT=[]
for perm in permutations(range(3)):
    t=[]
    for i,j in inside:
        bary=(i,j-i,7-j)
        x,y,z=(bary[k] for k in perm)
        t.append(inside.index((x,x+y)))
    ids=(B.astype(np.int32)@(1<<np.array(t,dtype=np.int32)))
    T=np.concatenate((ids,ids+N))
    assert set(T[K])==set(K)
    TT.append(T.astype(np.int32))
raw=b"".join([neg1.tobytes(),neg2.tobytes(),np.stack(TT).tobytes(),
              np.array(K,dtype=np.int32).tobytes(),F.tobytes(),np.array(I,dtype=np.int32).tobytes()])
src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U=uint64_t;
const int N=32768,S=2*N,NK=BASIS;
const U ALL=(U(1)<<63)-1;
U m1[S],m2[S];
int T[6][S],K[NK],ii[15];
int8_t F[63][36];
bool basis[S];int mini[S],rh[63][4],ip[36];
int inv(int u){return u^N;}
int dif(int v,int u){ // id of v-u if it is a signed indicator
    int a=v&(N-1),b=u&(N-1);
    if((v^u)&N)return (a&b)?-1:((a|b)|(v&N));
    if((b&~a)==0)return (a^b)|(v&N);
    if((a&~b)==0)return (a^b)|(inv(v)&N);
    return -1;
}
unsigned code(int u,int v){if(u>v)swap(u,v);return (unsigned(u)<<16)|unsigned(v);}
unsigned rep(int u,int v){
    unsigned k=code(u,v);
    for(auto &t:T)k=min(k,code(t[u],t[v]));
    return k;
}
struct Query {U a,b;int ex1,ex2;};
// A binary decision tree for subset queries on the 65,534 full indicator
// requirements. A leaf still tests the complete masks, including thresholds 2.
struct Node{int l=-1,r=-1,from=0,to=0;U bit=0;bool second=false;};
vector<Node> tree;
vector<int> order;
int build(int from,int to){
    int id=tree.size();tree.emplace_back();tree[id].from=from;tree[id].to=to;
    if(to-from<=12)return id;
    int count[126]{};
    for(int j=from;j<to;j++){
        int i=order[j];
        for(U a=m1[i];a;a&=a-1)count[__builtin_ctzll(a)]++;
        for(U b=m2[i];b;b&=b-1)count[63+__builtin_ctzll(b)]++;
    }
    int best=-1,quality=0;
    for(int k=0;k<126;k++){
        int q=min(count[k],to-from-count[k]);if(q>quality){quality=q;best=k;}
    }
    if(best<0)return id;
    U bit=U(1)<<(best%63);bool second=best>=63;
    int mid=partition(order.begin()+from,order.begin()+to,
        [&](int i){return !((second?m2[i]:m1[i])&bit);})-order.begin();
    int l=build(from,mid),r=build(mid,to);
    tree[id].l=l;tree[id].r=r;tree[id].bit=bit;tree[id].second=second;return id;
}
int witness(int id,const Query&q){
    auto &n=tree[id];
    if(n.l<0){
        for(int j=n.from;j<n.to;j++){
            int i=order[j];
            if(i!=q.ex1&&i!=q.ex2&&!(m1[i]&~q.a)&&!(m2[i]&~q.b))return i;
        }
        return -1;
    }
    if((n.second?q.b:q.a)&n.bit){
        int w=witness(n.r,q);if(w>=0)return w;
    }
    return witness(n.l,q);
}
int value(int u,int p){return ((u>>p)&1)*((u&N)?-1:1);}
int slope(int u,int r){
    U bit=U(1)<<r;return int(bool(m1[inv(u)]&bit))+int(bool(m2[inv(u)]&bit))
                      -int(bool(m1[u]&bit))-int(bool(m2[u]&bit));
}
using X=array<int,15>;
using H=array<int,36>;
struct Poly{
    int u,v,L[63]; long long count=0;X extra{};bool found=false;
    Poly(int a,int b):u(a),v(b){
        for(int r=0;r<63;r++)L[r]=max({0,-slope(u,r),-slope(v,r)});
    }
    bool prescribed(const X&x,int m)const{
        int p=-1,q=-1,det=0;
        for(int j=0;j<15&&!det;j++)for(int k=0;k<j&&!det;k++){
            det=value(u,k)*value(v,j)-value(v,k)*value(u,j);p=k;q=j;
        }
        assert(det);
        int a=x[p]*value(v,q)-x[q]*value(v,p),b=value(u,p)*x[q]-value(u,q)*x[p];
        if(a%det||b%det)return false;
        a/=det;b/=det;
        if(a<0||b<0||a+b>m)return false;
        for(int t=0;t<15;t++)if(x[t]!=a*value(u,t)+b*value(v,t))return false;
        return true;
    }
    void visit(H lo,H hi,int m){
        if(found)return;
        for(;;){
            bool ch=false;
            for(int r=0;r<63;r++){
                auto &t=rh[r];int slack=m*L[r]+hi[t[0]]+hi[t[1]]-lo[t[2]]-lo[t[3]];
                if(slack<0)return;
                for(int j=0;j<2;j++){int k=t[j];if(hi[k]-slack>lo[k]){lo[k]=hi[k]-slack;ch=true;}}
                for(int j=2;j<4;j++){int k=t[j];if(lo[k]+slack<hi[k]){hi[k]=lo[k]+slack;ch=true;}}
            }
            if(!ch)break;
        }
        int k=-1;for(int t:ii)if(lo[t]<hi[t]&&(k<0||hi[t]-lo[t]<hi[k]-lo[k]))k=t;
        if(k<0){
            X x;for(int i=0;i<15;i++)x[i]=lo[ii[i]];
            ++count;if(!prescribed(x,m)){extra=x;found=true;}return;
        }
        for(int a=lo[k];a<=hi[k]&&!found;a++){H l=lo,h=hi;l[k]=h[k]=a;visit(l,h,m);}
    }
    void scan(int m){
        // q=2*(-i^2-j^2+ij)+26*j+14*i has all rhombus slacks 2,
        // partition boundary and total 182. Thus x+m*q is an ordinary
        // hive for every x in this minimum-slack fiber (max L <= 2).
        // Both m*q and that hive have entries in [0,182m].
        H l{},h{};for(int k:ii){l[k]=-182*m;h[k]=182*m;}
        found=false;count=0;visit(l,h,m);
    }
};
template<class T>void rd(T*p,size_t n){if(fread(p,sizeof(T),n,stdin)!=n)abort();}
int main(){
    rd(m1,S);rd(m2,S);for(auto&t:T)rd(t,S);rd(K,NK);
    for(auto&r:F)rd(r,36);rd(ii,15);
    fill(ip,ip+36,-1);for(int k=0;k<15;k++)ip[ii[k]]=k;
    for(int r=0;r<63;r++){int a=0,b=2;for(int k=0;k<36;k++)if(F[r][k])rh[r][F[r][k]==1?a++:b++]=k;}
    for(int i:K)basis[i]=true;
    for(int i=0;i<S;i++){mini[i]=i;for(auto&t:T)mini[i]=min(mini[i],t[i]);}
    for(int i=1;i<S;i++)if(i!=N)order.push_back(i);build(0,order.size());
    long long shapes=0,para=0,ind=0;
    vector<pair<int,int>> left;
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    for(int i=0;i<NK;i++){
        int u=K[i];if(mini[u]!=u)continue;
        U un=m1[u],un2=m2[u],up=m1[inv(u)],up2=m2[inv(u)];
        for(int j=i+1;j<NK;j++){
            int v=K[j];if(v==inv(u)||mini[v]<u)continue;
            unsigned key=code(u,v);
            if(rep(u,v)!=key)continue;
            int d=dif(v,u);
            if(d>=0&&basis[d]&&(rep(inv(u),d)<key||rep(inv(v),inv(d))<key))continue;
            ++shapes;
            U vn=m1[v],vn2=m2[v],vp=m1[inv(v)],vp2=m2[inv(v)];
            U gt=(up2&~vp2)|(up&~vp)|(~un&vn)|(~un2&vn2);
            U lt=(vp2&~up2)|(vp&~up)|(~vn&un)|(~vn2&un2);
            if(!(un&vn)||!(up&gt)||!(vp&lt)){++para;continue;}
            U l=un|vn,l2=un2|vn2;
            if(witness(0,{l,l2,u,v})>=0||
               witness(0,{up|(l&~un)|(l2&~un2),up2|(l&up)|(l2&~un),inv(u),d})>=0||
               witness(0,{vp|(l&~vn)|(l2&~vn2),vp2|(l&vp)|(l2&~vn),inv(v),d<0?-1:inv(d)})>=0){
                ++ind;continue;
            }
            left.emplace_back(u,v);
        }
    }
    cout<<"all unordered triangle shapes up to reanchoring and S3 "<<shapes
        <<" parallelogram fourth "<<para<<" other indicator fourth "<<ind<<" survive "<<left.size()
        <<" sec "<<sec()<<endl;
    long long checked=0,killed=0;vector<pair<int,int>> viable;
    for(auto [u,v]:left){
        if(sec()>185)break;
        Poly p(u,v);p.scan(1);++checked;
        if(p.found)++killed;
        else{assert(p.count==3);viable.emplace_back(u,v);}
    }
    cout<<"minimum-slack exact base tests "<<checked<<" fourth "<<killed
        <<" precisely three "<<viable.size()<<" sec "<<sec()<<endl;
    // These are lower-bound slacks, not necessarily realizable. An excess
    // here makes the shape a candidate for the equilibrium/no-fourth oracle,
    // not yet an LR counterexample.
    long long tight=0,beyond=0,processed=0;
    vector<pair<int,int>> seeds;
    for(auto [u,v]:viable){
        if(sec()>242)break;
        Poly p(u,v);p.scan(15);++processed;
        if(p.found){
            ++beyond;if(seeds.size()<16){seeds.emplace_back(u,v);
                cout<<"MINIMUM-SLACK SEED "<<u<<" "<<v<<" extra15 ";
                for(int k:p.extra)cout<<k<<",";cout<<endl;}
        }else{assert(p.count==136);++tight;}
    }
    cout<<"minimum-slack 15-fold tests "<<processed<<" exactly 136 "<<tight
        <<" outside "<<beyond<<" sec "<<sec()<<endl;
}
'''
compiler=shutil.which("g++") or shutil.which("clang++")
assert compiler
with tempfile.TemporaryDirectory() as td:
    path=os.path.join(td,"pairs.cpp")
    with open(path,"w") as f:f.write(src.replace("BASIS",str(len(K))))
    exe=os.path.join(td,"pairs")
    subprocess.run([compiler,"-std=c++17","-O3","-march=native",path,"-o",exe],check=True)
    subprocess.run([exe],input=raw,check=True,timeout=273)
```
