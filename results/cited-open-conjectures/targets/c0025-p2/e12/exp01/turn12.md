```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Enumerate the entire overgroup interval of each order-2520 seed from turn 11.
# Blocks through K in the action on G/K correspond bijectively to subgroups
# containing K. This also produces permutation models for all maximal overgroups.
V = [v + ((v.bit_count() & 1) << 8) for v in range(256)]
def pack(f):
    return sum((f(V[1 << j]) & 255) << (8*j) for j in range(8))
def coords(p):
    return pack(lambda v: sum(1 << p[j] for j in range(9) if v >> j & 1))
def reflection(r,v):
    return v ^ (r if (r & v).bit_count() & 1 else 0)
def from_frame(s):
    cols = [int(s[i:i+3],16) for i in range(0,len(s),3)]
    assert len(cols)==9
    def f(v):
        a = 0
        for i,c in enumerate(cols):
            if (v >> i) & 1:
                a ^= c
        return a
    return pack(f)

gs = [coords([1,2,0,3,4,5,6,7,8]),coords([1,2,3,4,5,6,7,8,0]),
      pack(lambda v:reflection(63,reflection(3,v)))]
x = coords([0,1]+[2+(j+1)%7 for j in range(7)])
ys = [0x0104dab7bdaf203f,0x01086f7d3ff2045f,0x0408204080100201]
# Representatives and centralizers, in exactly the local class order of turn 1.
data = '''
1fe1fd1fb1f71ef1df1bf17f0ff 174182400
1fe1fd1fb1f71ef1df17f0ff1bf 77760
1fe1fd1fb1f71ef1bf1df0ff17f 46080
1fe1fd1fb1f71df1bf17f0ff1ef 300
1fe1fd1fb1ef1f71bf17f0ff1df 192
1fe1fd1fb1ef1df1f717f0ff1bf 648
1fe1fd1f71fb1df1ef17f0ff1bf 288
1fe1fd1f71ef1df1bf17f0ff1fb 7
1fe1fb1fd1ef1f71bf1df0ff17f 3072
1fe1fb1fd1ef1df1bf17f0ff1f7 24
1fe1fb1f71fd1df1bf17f0ff1ef 15
1fe1fb1f71ef1fd1bf17f0ff1df 64
1fd1fe1f71fb1df1bf17f0ff1ef 20
1fd1fe1f71ef1fb1bf17f0ff1df 24
1fd1fb1fe1ef1df1f717f0ff1bf 1944
1fd1fb1f71ef1df1bf17f0ff1fe 27
1fd1fb1f71ef1df1bf0ff1fe17f 27
1c21c11c41c81e01bf17f0ff1d0 32
1c21c11c41d01e01c817f0ff1bf 72
1c21c11c81c41e01d01bf17f0ff 110592
1c21c11c81c41e01d017f0ff1bf 1728
1c21c11c81c41bf17f1e01d00ff 512
1c21c11c81d01e01bf1c417f0ff 216
1c21c11c81d01e01bf17f0ff1c4 27
1c21c11c81bf1e017f1d00ff1c4 36
1c21c41c11c81e01bf17f1d00ff 216
1c21c41c11c81e01bf0ff17f1d0 216
1c21c41c11c81bf17f1e01d00ff 144
1c21c41c11d01e01bf17f0ff1c8 144
1c21c41c11d01e01bf0ff1c817f 144
1c21c41c11bf17f0ff1d01e01c8 1728
1c21c41c11bf0ff17f1d01c81e0 1728
1c21c41c81c11e01bf17f0ff1d0 32
1c21c41c81d01c11bf17f0ff1e0 300
1c21c41c81d01c11bf0ff1e017f 300
1c21c41c81d01e01c117f0ff1bf 216
1c21c41c81d01bf1e017f0ff1c1 15
1c21c41c81d01bf1e00ff1c117f 15
1c21c41c81d01bf17f1e01c10ff 72
1c21c41c81d01bf0ff1e017f1c1 72
1c21c41c81bf1d017f1e00ff1c1 24
1c21c41c81bf1d017f0ff1c11e0 24
1c21c41bf1c81e017f1d00ff1c1 20
1c21c41bf1c81e017f0ff1c11d0 20
1c21c41bf1d01e017f1c81c10ff 192
1c21c41bf1d01e00ff1c817f1c1 192
1c11c21c41c81bf17f1e01d00ff 4608
13413812c1c10ff11c1831c2143 288
13413812c1c10ff11c1c2143183 288
1341381c11c214318311c12c0ff 46080
1341381c11c218314312c11c0ff 46080
1c21c41c101702700f0b8138078 77760
1c21c41c101702700f1380780b8 77760
'''
rr = [(from_frame(s),int(c)) for s,c in (l.split() for l in data.strip().splitlines())]
assert len(rr)==53 and sum(174182400//c for _,c in rr)==174182400

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint64_t;
using Perm=vector<int>;
using Steps=array<Perm,3>;
const M E=0x8040201008040201ULL,L=0x0101010101010101ULL;
const int G=174182400, d=69120;
M gs[3], X, Y[3], R[53];
int central[53];
inline M mul(M a,M b){
    M z=0;
    for(int i=0;i<8;i++)z^=((b>>i)&L)*((a>>(8*i))&255);
    return z;
}
inline int act(M a,int v){
    int z=0;
    while(v){int j=__builtin_ctz((unsigned)v);z^=(a>>(8*j))&255;v&=v-1;}
    return z;
}
struct Level {vector<pair<int,M>> choices;};
struct Canon {
    vector<Level> levels;
    Canon(M y){
        vector<M> h={E};unordered_set<M> seen={E};
        for(size_t i=0;i<h.size();i++)for(M g:{X,y}){
            M a=mul(g,h[i]);if(seen.insert(a).second)h.push_back(a);
        }
        assert(h.size()==2520);
        while(h.size()>1){
            int best=257,b=0;
            for(int v=1;v<256;v++){
                bool used[256]={};int len=0;
                for(M k:h){int u=act(k,v);if(!used[u]){used[u]=true;len++;}}
                if(len>1 && len<best){best=len;b=v;}
            }
            assert(b);
            Level l;M tr[256]={};vector<M> stab;
            for(M k:h){int u=act(k,b);if(!tr[u])tr[u]=k;if(u==b)stab.push_back(k);}
            for(int i=0;i<256;i++)if(tr[i])l.choices.emplace_back(i,tr[i]);
            assert(l.choices.size()*stab.size()==h.size());
            levels.push_back(l);h.swap(stab);
        }
    }
    M operator()(M a) const {
        for(auto &l:levels){
            int best=256;M t=0;
            for(auto [b,h]:l.choices){
                int j=act(a,b);if(j<best){best=j;t=h;}
            }
            if(t!=E)a=mul(a,t);
        }
        return a;
    }
};
struct DSU {
    Perm p;int count;
    DSU(int d):p(d,-1),count(d){}
    int root(int i){int j=i;while(p[j]>=0)j=p[j];while(i!=j){int k=p[i];p[i]=j;i=k;}return j;}
    bool join(int i,int j){
        i=root(i);j=root(j);if(i==j)return false;
        if(p[i]>p[j])swap(i,j);
        p[i]+=p[j];p[j]=i;count--;return true;
    }
};
// Least invariant equivalence identifying 0 and j. Only accepted forest
// edges need propagation: images of a redundant edge are implied by a path.
Perm principal(const Steps& m,int j){
    int n=m[0].size();DSU u(n);
    vector<pair<int,int>> q={{0,j}};q.reserve(1+3*n);
    for(size_t k=0;k<q.size();k++){
        auto [a,b]=q[k];if(!u.join(a,b))continue;
        if(u.count==1)return {};
        for(auto &s:m)q.emplace_back(s[a],s[b]);
    }
    Perm lab(n,-1),out(n);int next=0;
    for(int i=0;i<n;i++){
        int r=u.root(i);if(lab[r]<0)lab[r]=next++;
        out[i]=lab[r];
    }
    assert(n%next==0);
    for(int i=0;i<n;i++)if(u.p[i]<0)assert(-u.p[i]==n/next);
    return out;
}
struct Part{Perm eq;bool maximal=false;};
void test(int seed){
    Canon canon(Y[seed]);
    vector<M> t={canon(E)};unordered_map<M,int> id={{t[0],0}};
    Steps m;
    for(size_t i=0;i<t.size();i++)for(int k=0;k<3;k++){
        M a=canon(mul(gs[k],t[i]));
        auto [it,ok]=id.emplace(a,(int)t.size());if(ok)t.push_back(a);
        m[k].push_back(it->second);
    }
    assert(t.size()==d);
    DSU ko(d);
    for(int i=0;i<d;i++)for(M a:{X,Y[seed]})ko.join(i,id.at(canon(mul(a,t[i]))));
    map<int,int> orb;
    for(int i=0;i<d;i++)orb.emplace(ko.root(i),i);
    vector<int> anchors;
    for(auto a:orb)anchors.push_back(a.second);
    sort(anchors.begin(),anchors.end());assert(anchors[0]==0);
    printf("Seed %d: index %d, double cosets %zu\n",seed+1,d,anchors.size());fflush(stdout);

    auto signature=[&](const Perm& v){
        string key;for(int a:anchors)key+=char(v[a]==0);
        return key;
    };
    deque<Part> all;Perm eye(d);iota(eye.begin(),eye.end(),0);
    set<string> known={signature(eye)};all.push_back({eye});
    vector<int> basic;
    for(size_t i=0;i<all.size();i++){
        auto &p=all[i];
        int n=1+*max_element(p.eq.begin(),p.eq.end());
        Perm rep(n,-1);
        for(int j=0;j<d;j++)if(rep[p.eq[j]]<0)rep[p.eq[j]]=j;
        Steps quotient;
        for(int k=0;k<3;k++){
            quotient[k].resize(n);
            for(int j=0;j<n;j++)quotient[k][j]=p.eq[m[k][rep[j]]];
            for(int j=0;j<d;j++)assert(quotient[k][p.eq[j]]==p.eq[m[k][j]]);
        }
        // Every proper overgroup is generated over K by principal proper
        // overgroups. On a quotient, adjoin each one until all joins close.
        const vector<int> candidates=(i==0?anchors:basic);
        set<int> checked;
        bool maximal=true;
        for(int a:candidates){
            int j=p.eq[a];if(!j || !checked.insert(j).second)continue;
            Perm lab=principal(quotient,j);if(lab.empty())continue;
            maximal=false;
            Perm v(d);for(int k=0;k<d;k++)v[k]=lab[p.eq[k]];
            if(known.insert(signature(v)).second){
                all.push_back({move(v)});
                if(i==0)basic.push_back(a);
            }
        }
        p.maximal=maximal;
    }
    map<int,int> histogram;
    int least=G,nmax=0;
    for(auto &p:all){
        int n=1+*max_element(p.eq.begin(),p.eq.end());
        histogram[n]++;
        if(!p.maximal)continue;
        nmax++;
        Perm rep(n,-1);
        for(int i=0;i<d;i++)if(rep[p.eq[i]]<0)rep[p.eq[i]]=i;
        int D=0;long long burnside=0;
        vector<int> zeros;
        for(int k=0;k<53;k++){
            int fix=0;vector<bool> used(n);
            for(int j=0;j<n;j++){
                int f=p.eq[id.at(canon(mul(R[k],t[rep[j]])))];
                assert(!used[f]);used[f]=true;fix+=(f==j);
            }
            burnside+=1LL*(G/central[k])*fix;
            if(!fix){zeros.push_back(k);D+=G/central[k];}
        }
        assert(burnside==G);
        least=min(least,D);int h=gcd(D,G);
        printf("MAX seed=%d index=%d D=%d delta=%d/%d gap=%lld zeros(ID:C)",
               seed+1,n,D,D/h,G/h,325LL*D-89LL*G);
        for(int k:zeros)printf(" %d:%d",k+1,central[k]);
        puts("");
    }
    assert(nmax);
    printf("Seed %d all proper overgroups including seed, index:multiplicity",seed+1);
    for(auto [i,count]:histogram)printf(" %d:%d",i,count);
    printf("\nMaximal overgroups %d, least D %d\n",nmax,least);fflush(stdout);
}
int main(){
    for(auto &g:gs)cin>>g;cin>>X;for(auto &y:Y)cin>>y;
    int mass=0;for(int i=0;i<53;i++){cin>>R[i]>>central[i];assert(G%central[i]==0);mass+=G/central[i];}
    assert(mass==G && R[0]==E);
    for(int i=0;i<3;i++)test(i);
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert compiler is not None
with tempfile.TemporaryDirectory() as td:
    source,exe = Path(td)/"blocks.cpp",Path(td)/"blocks"
    source.write_text(src)
    subprocess.run([compiler,"-std=c++17","-O3",str(source),"-o",str(exe)],check=True)
    inputs = gs+[x]+ys+[z for pair in rr for z in pair]
    subprocess.run([str(exe)],input=" ".join(map(str,inputs))+"\n",text=True,
                   check=True,timeout=275)
```
