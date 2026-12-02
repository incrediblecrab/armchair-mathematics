```python
import subprocess
import tempfile
from pathlib import Path
from itertools import combinations_with_replacement, product
from collections import Counter

source = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint32_t;
using T=uint64_t;
using G=array<U,17>;
using C=array<int,17>;
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
void edge(G& g,int a,int b){assert(a!=b && !(g[a]&(1u<<b)));g[a]|=1u<<b;g[b]|=1u<<a;}
void del(G& g,int a,int b){assert(g[a]&(1u<<b));g[a]^=1u<<b;g[b]^=1u<<a;}
int port(const G& g,int n){for(int i=0;i<n;i++)if(pc(g[i])==2)return i;return -1;}

struct Canon{
    const G& g;
    int n;
    G best;
    int compress(const array<T,17>& key,C& c){
        C ord{};
        for(int i=0;i<n;i++)ord[i]=i;
        sort(ord.begin(),ord.begin()+n,[&](int a,int b){return key[a]<key[b];});
        int k=0;
        for(int i=0;i<n;i++){
            k+=(i==0 || key[ord[i]]!=key[ord[i-1]]);
            c[ord[i]]=k-1;
        }
        return k;
    }
    void visit(C c,int k){
        while(k<n){
            array<T,17> key{};
            for(int i=0;i<n;i++){
                int t[3]={0,0,0}, j=0;
                for(U s=g[i];s;s&=s-1)t[j++]=c[lo(s)]+1;
                if(t[0]>t[1])swap(t[0],t[1]);
                if(t[1]>t[2])swap(t[1],t[2]);
                if(t[0]>t[1])swap(t[0],t[1]);
                key[i]=(((c[i]*32+t[0])*32+t[1])*32+t[2]);
            }
            int h=compress(key,c);
            if(h==k)break;
            k=h;
        }
        if(k==n){
            G x{};
            for(int i=0;i<n;i++)
                for(U s=g[i];s;s&=s-1)x[c[i]]|=1u<<c[lo(s)];
            if(x<best)best=x;
            return;
        }
        C cnt{};
        for(int i=0;i<n;i++)cnt[c[i]]++;
        int b=-1;
        for(int j=0;j<k;j++)
            if(cnt[j]>1 && (b<0 || cnt[j]<cnt[b]))b=j;
        for(int i=0;i<n;i++)if(c[i]==b){
            C d=c;d[i]=k;visit(d,k+1);
        }
    }
    G run(){
        best.fill(~U(0));
        array<T,17> key{};
        for(int i=0;i<n;i++){
            U seen=0,layer=1u<<i;
            while(layer){
                U next=0;int arcs=0;
                for(U s=layer;s;s&=s-1){
                    U a=g[lo(s)];next|=a;arcs+=pc(a&layer);
                }
                key[i]=key[i]*1009+pc(layer)+32*arcs+1;
                seen|=layer;layer=next&~seen;
            }
            assert(pc(seen)==n);
        }
        C c{};int k=compress(key,c);visit(c,k);
        return best;
    }
};

set<G> levels[18];
void save(const G& g,int n){
    int ports=0;
    for(int i=0;i<n;i++){int d=pc(g[i]);assert(d==2||d==3);ports+=(d==2);}
    assert(ports==(n%2));
    Canon f{g,n,{}};levels[n].insert(f.run());
}
void generate(int n){
    if(n==4){
        G g{};for(int a=0;a<4;a++)for(int b=0;b<a;b++)edge(g,a,b);save(g,4);
        return;
    }
    for(const G& g:levels[n-1]){
        int p=port(g,n-1),v=n-1;
        for(int a=0;a<v;a++)for(U s=g[a]&((1u<<a)-1);s;s&=s-1){
            int b=lo(s);
            if(a==p || b==p)continue;
            G h=g;del(h,a,b);edge(h,v,a);edge(h,v,b);
            if(p>=0)edge(h,v,p);
            save(h,n);
        }
    }
    if(n%2){
        for(const G& g:levels[n-2]){
            int p=port(g,n-2),a=lo(g[p]),b=lo(g[p]&(g[p]-1));
            int x=n-2,y=n-1;
            G h=g;del(h,p,a);del(h,p,b);edge(h,x,a);edge(h,y,b);
            edge(h,p,x);edge(h,p,y);edge(h,x,y);save(h,n);
        }
        for(const G& g:levels[n-4]){
            int t=port(g,n-4),p=n-4,x=n-3,y=n-2,z=n-1;
            G h=g;edge(h,p,x);edge(h,p,y);edge(h,x,y);
            edge(h,x,z);edge(h,y,z);edge(h,z,t);save(h,n);
        }
    }
}

int id[17][17][17],orderB[1024];
T col[1024][17],eqpop[1024][17],nae[1024][680];
void tables(){
    int idx=0;
    for(int a=0;a<17;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){
        int perm[3]={c,b,a};
        do{id[perm[0]][perm[1]][perm[2]]=idx;}while(next_permutation(perm,perm+3));
        idx++;
    }
    assert(idx==680);
    for(int h=0;h<1024;h++){
        orderB[h]=(h*593+341)&1023;
        for(int j=0;j<64;j++){
            U m=64*h+j;T bit=T(1)<<j;
            eqpop[h][pc(m)]|=bit;
            for(U s=m;s;s&=s-1)col[h][lo(s)]|=bit;
        }
        for(int a=0;a<17;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++){
            T x=col[h][a],y=col[h][b],z=col[h][c];
            nae[h][id[a][b][c]]=(x|y|z)&~(x&y&z);
        }
    }
}

int main(){
    for(int n=4;n<=17;n++){
        generate(n);
        cout<<"ORDER "<<n<<" "<<levels[n].size()<<endl;
    }
    assert(levels[15].size()==7618 && levels[16].size()==4060);
    tables();
    long count[2][3]{};
    using Key=pair<U,U>;
    map<Key,pair<int,G>> noL;
    for(const G& g:levels[17]){
        int p=port(g,17),a=lo(g[p]),b=lo(g[p]&(g[p]-1));
        int tri=(g[a]>>b)&1;
        auto label=[&](int v){return v==p?16:v-(v>p);};
        vector<int> q;
        for(int i=0;i<17;i++)for(U s=g[i];s;s&=s-1)
            for(U t=s&(s-1);t;t&=t-1)q.push_back(id[label(i)][label(lo(s))][label(lo(t))]);
        assert(q.size()==49);
        sort(q.begin(),q.end());q.erase(unique(q.begin(),q.end()),q.end());
        bool L=false;
        for(int h:orderB){
            T z=eqpop[h][8];
            for(int k:q){if(!z)break;z&=nae[h][k];}
            if(z){L=true;break;}
        }
        if(L){count[tri][0]++;continue;}
        // O,S bits encode black vertex counts with the external parent black.
        U O=0,S=0;
        for(int h=0;h<1024;h++){
            T z=~T(0);for(int k:q){z&=nae[h][k];if(!z)break;}
            T free=z&col[h][label(a)]&col[h][label(b)];
            for(int j=0;j<=16;j++){
                if(z&eqpop[h][j])O|=1u<<j;
                if(free&eqpop[h][j])S|=1u<<(17-j);
            }
        }
        assert(!(O&(1u<<8)));
        bool R=(O&(1u<<9)) && (S&(1u<<8));
        count[tri][R?1:2]++;
        auto& rec=noL[{O,S}];if(!rec.first)rec.second=g;rec.first++;
    }
    for(int i=0;i<2;i++)
        cout<<"TRI "<<i<<" L "<<count[i][0]<<" noL_R "<<count[i][1]
            <<" neither "<<count[i][2]<<endl;
    for(auto& it:noL){
        cout<<"PROFILE "<<it.first.first<<" "<<it.first.second<<" "<<it.second.first;
        for(U x:it.second.second)cout<<" "<<x;
        cout<<endl;
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "arms.cpp").write_text(source)
    subprocess.run(["c++", "-O3", "-std=c++17", str(p / "arms.cpp"), "-o", str(p / "arms")], check=True)
    profiles = [((-1,), ()), ((1,), (-1,))]
    proc = subprocess.Popen([str(p / "arms")], stdout=subprocess.PIPE, text=True)
    for line in proc.stdout:
        if not line.startswith("PROFILE"):
            print(line.strip(), flush=True)
            continue
        O, S, count, *adj = map(int, line.split()[1:])
        weights = lambda bits: tuple(2*j-17 for j in range(18) if bits >> j & 1)
        prof = weights(O), weights(S)
        assert len(adj) == 17
        print("NO_L_PROFILE", prof, "multiplicity", count, "representative adjacency masks", adj, flush=True)
        if not (1 in prof[0] and -1 in prof[1]):
            profiles.append(prof)
    assert proc.wait() == 0
    histogram = Counter()
    for triple in combinations_with_replacement(range(len(profiles)), 3):
        targets = set()
        for modes in ((0,0,0), (1,0,0), (0,1,0), (0,0,1)):
            for w in product(*(profiles[i][s] for i,s in zip(triple,modes))):
                D = 1 + sum(w)
                if D in (-2,0,2):
                    targets.add(D)
        histogram[tuple(sorted(targets))] += 1
        if not targets:
            print("FAILED_TRIPLE", triple, [profiles[i] for i in triple])
    print("TRIPLE_TARGET_HISTOGRAM", sorted(histogram.items()))
```
