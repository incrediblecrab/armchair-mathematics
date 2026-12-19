```python
import base64, itertools as it, json, pathlib, subprocess, tempfile, time, zlib
import networkx as nx

work = pathlib.Path(tempfile.mkdtemp(prefix="packing4-", dir=".")).resolve()
print("Experiment directory:", work, flush=True)
cat = "eNpt1E1vwyAMBuB7/5RNnAiyaAJKpO5Gum5abz30/0szkISP5JY8emtsCB3fBo386v1l4icFjrRbpvhiYCZv4fvyyS8ImmDGER94g1UsgVsk3rDPoh0SGhwasU1GotoyCgyB5UwPv40M8FPKApx5bsJ1LAoUoPxFbx2GX2lOzUCPrFeEqM636viR9V6q4CxPJmlqVYKtNE3Gq/pOtNqDhQ6P6kAsWWfeCRfqAnysGmfnSXmyorNVh9CvpL8TPWQlr3aFvd9VVeyXbKm8i6nuo1YKqtsshc40jbXKcLSHrORssWe7EphGKa7GWdfqoQJ/B5T6bVSmCpvavJNWdrLWIWZbDV+l9vsJFWpBqFrHeMa1bhOLqVbFqmVdN01stLjX2p9mw5dqgG9j1iWdJvfblZrqcoX+RHWZDTcg7XrZ73U9+SqrDWdFm40asy9ha12nUKWm76zqLGu1Wtr1UAGeJ+qLfdh1v0Px30Lz7iAsMPIFyxo6Swrvf13JXNk="
bases = zlib.decompress(base64.b64decode(cat)).splitlines()
assert len(bases) == 61
(work / "bases.g6").write_bytes(b"\n".join(bases) + b"\n")

driver = r'''
import itertools as it, json
from pathlib import Path
import networkx as nx

def fragments(bases, directory, stem):
    directory = Path(directory)
    cnt = [0, 0]
    weight = [0, 0]
    disconnected = [0, 0]
    idx = 0
    with (directory / (stem+".in")).open("w") as data, (directory / (stem+".jsonl")).open("w") as meta:
        for code in bases:
            G = nx.from_graph6_bytes(code)
            E = sorted(tuple(sorted(e)) for e in G.edges())
            aut = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
            for side, choices in enumerate((
                ((e,f) for e,f in it.combinations(E,2) if set(e).isdisjoint(f)),
                ((e,) for e in E)
            )):
                unseen = set(choices)
                while unseen:
                    cut = min(unseen)
                    images = {tuple(sorted(tuple(sorted((a[u],a[v]))) for u,v in cut)) for a in aut}
                    assert images <= unseen
                    unseen -= images
                    mult = len(images)
                    H = G.copy()
                    if side == 0:
                        H.remove_edges_from(cut)
                        ports = sum(cut, ())
                    else:
                        (u,v), = cut
                        ports = tuple(sorted(set(G[u]) - {v})) + tuple(sorted(set(G[v]) - {u}))
                        H.remove_nodes_from((u,v))
                    assert len(set(ports)) == 4 and all(H.degree(p)==2 for p in ports)
                    verts = sorted(H)
                    label = {v:i for i,v in enumerate(verts)}
                    adj = [sum(1<<label[w] for w in H[v]) for v in verts]
                    print(idx,side,mult,len(H),*(label[p] for p in ports),*adj,file=data)
                    print(json.dumps([idx,side,code.decode(),cut,mult,ports]),file=meta)
                    cnt[side] += 1
                    weight[side] += mult
                    disconnected[side] += int(not nx.is_connected(H))
                    idx += 1
    print(stem, "orbit counts", cnt, "labelled deletion counts", weight,
          "disconnected fragment orbits (included)", disconnected, flush=True)
'''
(work / "frag.py").write_text(driver)
exec(driver)
fragments(bases, work, "small")

cpp = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint32_t;
using W=uint64_t;
using Table=array<W,4>;
int bit(U b){return __builtin_ctz(b);}
int pc(U b){return __builtin_popcount(b);}
int pairbit[4][4], cliqueMask[16];
bool ok[48][48];
int clr(int s){return s/12;}
int cdist(int s){return s%12/4;}
int ddist(int s){return s%4;}
int digit(U sig,int i){return (sig>>(6*i))&63;}
struct Sig{ U val; int dm; };
struct F{
    int id,side,mult,n,p[4],adj=0;
    vector<Sig> sig;
    Table low{},allow{};
    unordered_map<U,bool> memo;
};
int lowcode(U x){
    int m=0,t=0;
    for(int i=0;i<4;i++){
        int s=digit(x,i);
        if(clr(s)>=2)return -1;
        m |= clr(s)<<i;
        t |= (ddist(s)==1)<<i;
    }
    return 16*m+t;
}
void put(Table& T,int k){T[k/64] |= W(1)<<(k%64);}
struct Enum{
    int n,p[4];
    U ball[4][32]{},paint[4]{};
    bool first=true;
    unordered_set<U> profiles;
    W leaves=0;
    void rec(U rem,U a,U b,U c,U d){
        if(!rem){
            ++leaves;
            U x=0;
            for(int i=0;i<4;i++){
                int v=p[i]; U h=U(1)<<v;
                int col=(paint[0]&h)?0:(paint[1]&h)?1:(paint[2]&h)?2:3;
                int z=(col==2)?0:(paint[2]&ball[0][v])?1:2;
                int t=(col==3)?0:(paint[3]&ball[0][v])?1:(paint[3]&ball[2][v])?2:3;
                x |= U(12*col+4*z+t)<<(6*i);
            }
            profiles.insert(x);
            return;
        }
        if(rem&~(a|b|c|d))return;
        U ab=a&b, cd=c&d, ax=a|b, cx=c|d;
        U options=rem&~(ab|cd|(ax&cx));
        if(!options)options=rem&~((ab&cx)|(cd&ax));
        if(!options)options=rem&~(ab&cd);
        if(!options)options=rem;
        U h=options&(-options); int v=bit(h);
        rem ^= h;
        if(a&h){paint[0]^=h;rec(rem,a&~ball[0][v],b,c,d);paint[0]^=h;}
        if(b&h){paint[1]^=h;rec(rem,a,b&~ball[1][v],c,d);paint[1]^=h;}
        if(c&h){paint[2]^=h;rec(rem,a,b,c&~ball[2][v],d);paint[2]^=h;}
        if(d&h){paint[3]^=h;rec(rem,a,b,c,d&~ball[3][v]);paint[3]^=h;}
    }
    void run(F& f,istream& in){
        n=f.n; assert(n<32);
        copy(f.p,f.p+4,p);
        for(int i=0;i<n;i++){in>>ball[0][i];ball[1][i]=ball[0][i];}
        for(int r=2;r<=3;r++)for(int i=0;i<n;i++){
            U z=ball[r-1][i]; ball[r][i]=z;
            for(;z;z&=z-1)ball[r][i]|=ball[0][bit(z)];
        }
        for(int i=0;i<4;i++)for(int j=0;j<i;j++)
            if((ball[0][p[i]]>>p[j])&1)f.adj|=pairbit[i][j];
        U all=(U(1)<<n)-1;
        rec(all,all,all,all,all);
        for(U x:profiles){
            int d=0;
            for(int i=0;i<4;i++)if(clr(digit(x,i))==3)d|=1<<i;
            f.sig.push_back({x,cliqueMask[d]});
            int k=lowcode(x);
            if(k>=0){
                put(f.low,k);
                for(int t=0;t<16;t++)if(!(t&(k%16)))put(f.allow,16*((k/16)^15)+t);
            }
        }
        sort(f.sig.begin(),f.sig.end(),[](Sig a,Sig b){return a.val<b.val;});
    }
};
W newQueries=0;
bool rightAccept(F& r,Sig a,int ladj){
    if(a.dm&r.adj)return false;
    U key=(a.val<<6)|ladj;
    auto it=r.memo.find(key);
    if(it!=r.memo.end())return it->second;
    ++newQueries;
    int x[4];for(int i=0;i<4;i++)x[i]=digit(a.val,i);
    bool ans=false;
    for(Sig b:r.sig){
        if(b.dm&ladj)continue;
        if(ok[x[0]][digit(b.val,0)]&&ok[x[1]][digit(b.val,1)]&&
           ok[x[2]][digit(b.val,2)]&&ok[x[3]][digit(b.val,3)]){ans=true;break;}
    }
    if(r.memo.size()>65536)r.memo.clear();
    r.memo.emplace(key,ans);
    return ans;
}
struct Perm{array<int,4> p;int mask[16]{},adj[64]{};
    Sig move(Sig a) const{
        U v=0;
        for(int i=0;i<4;i++)v |= U(digit(a.val,p[i]))<<(6*i);
        return {v,adj[a.dm]};
    }
};
int main(int argc,char** argv){
    string stem=argv[1];
    ifstream in(stem+".in");
    ofstream bin(stem+".bin",ios::binary);
    ofstream fails(stem+".fail");
    assert(in && bin && fails);
    int h=0;
    for(int i=0;i<4;i++)for(int j=0;j<i;j++)pairbit[i][j]=pairbit[j][i]=1<<h++;
    for(int m=0;m<16;m++)for(int i=0;i<4;i++)for(int j=0;j<i;j++)
       if((m&(1<<i))&&(m&(1<<j)))cliqueMask[m]|=pairbit[i][j];
    for(int x=0;x<48;x++)for(int y=0;y<48;y++)
        ok[x][y]=clr(x)!=clr(y)&&cdist(x)+cdist(y)>=2&&ddist(x)+ddist(y)>=3;
    vector<Perm> perms;
    array<int,4> p{0,1,2,3};
    do{
        Perm t;t.p=p;
        for(int m=0;m<16;m++)for(int i=0;i<4;i++)t.mask[m]|=((m>>p[i])&1)<<i;
        for(int m=0;m<64;m++)for(int i=0;i<4;i++)for(int j=0;j<i;j++)
            if(m&pairbit[p[i]][p[j]])t.adj[m]|=pairbit[i][j];
        perms.push_back(t);
    }while(next_permutation(p.begin(),p.end()));
    vector<F> L,R;
    W leaves[2]{},ns[2]{};
    int empty[2]{},minS[2]{INT32_MAX,INT32_MAX},maxS[2]{},noLow[2]{};
    auto start=chrono::steady_clock::now();
    auto sec=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    for(;;){
        F f;
        if(!(in>>f.id>>f.side>>f.mult>>f.n))break;
        for(int& i:f.p)in>>i;
        Enum e;e.run(f,in); int t=f.side,k=f.sig.size();
        leaves[t]+=e.leaves;ns[t]+=k;empty[t]+=(k==0);
        noLow[t]+=(f.low==Table{});minS[t]=min(minS[t],k);maxS[t]=max(maxS[t],k);
        U header[3]={U(f.id),U(f.adj),U(k)};
        bin.write((char*)header,sizeof(header));
        for(auto s:f.sig)bin.write((char*)&s.val,4);
        (t==0?L:R).push_back(std::move(f));
    }
    bin.close();
    for(int t=0;t<=1;t++)
        cout<<"side "<<t<<" colourings "<<leaves[t]<<" signature sum "<<ns[t]<<" range "
            <<minS[t]<<".."<<maxS[t]<<" empty "<<empty[t]<<" no all-low "<<noLow[t]<<endl;
    cout<<"signature generation seconds "<<sec()<<endl;
    W outcome[3]{},weighted[3]{};
    for(F& l:L){
        for(const Perm& perm:perms){
            Table lo{};
            for(int j=0;j<4;j++)for(W w=l.low[j];w;w&=w-1){
                int k=64*j+__builtin_ctzll(w);
                put(lo,16*perm.mask[k/16]+perm.mask[k%16]);
            }
            vector<Sig> moved;
            int adj=perm.adj[l.adj];
            for(F& r:R){
                int kind=0;
                if(!((lo[0]&r.allow[0])|(lo[1]&r.allow[1])|(lo[2]&r.allow[2])|(lo[3]&r.allow[3]))){
                    kind=2;
                    size_t i=0;
                    for(Sig s:l.sig){
                        if(i==moved.size())moved.push_back(perm.move(s));
                        if(rightAccept(r,moved[i++],adj)){kind=1;break;}
                    }
                }
                ++outcome[kind];weighted[kind]+=W(l.mult)*r.mult;
                if(kind==2){
                    fails<<l.id<<" "<<r.id;
                    for(int i:perm.p)fails<<" "<<i;
                    fails<<endl;
                }
            }
        }
    }
    for(int i=0;i<3;i++)cout<<"outcome "<<i<<" orbit/matching cases "<<outcome[i]
                          <<" labelled cases "<<weighted[i]<<endl;
    cout<<"fallback uncached queries "<<newQueries<<" total seconds "<<sec()<<endl;
}
'''
(work / "join.cpp").write_text(cpp)
subprocess.run(["g++", "-std=c++17", "-O3", "join.cpp", "-o", "join"], cwd=work, check=True)
subprocess.run(["./join", "small"], cwd=work, check=True)
print("Archive bytes", (work/"small.bin").stat().st_size,
      "failure records, first five", (work/"small.fail").read_text().splitlines()[:5], flush=True)
```
