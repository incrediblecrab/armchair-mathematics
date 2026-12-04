```python
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import shutil, subprocess

# At a saturated v, every red neighbour w needs a directional class
# containing v. Its other members must be among the TEN blue neighbours
# of v. Test whether all fourteen red neighbours can obtain enough such
# classes simultaneously, using the fact that their deficits spend two
# separate budgets. Enumerate the row rather than fixing witness edges.
src=r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
using I=uint64_t;
U bit(int i){return U(1)<<i;}
U low(int k){return bit(k)-1;}
int pc(U x){return __builtin_popcount(x);}
int lo(U x){return __builtin_ctz(x);}
int hi(U x){return 31-__builtin_clz(x);}
struct G{
    int n=0; U b[25]{};
    void blue(int i,int j){b[i]|=bit(j);b[j]|=bit(i);}
    bool ap()const{
        U a[25],z[25];
        for(int i=0;i<n;++i)a[i]=b[i]&~low(i+1);
        for(int t=1;t<=6;++t){
            U seen=0,total=0;
            for(int i=0;i<n;++i){
                U row=b[i]&~low(i+1);
                z[i]=row&((t&1)?seen:(a[i]?low(hi(a[i])):0));
                seen|=a[i]; total|=z[i];
            }
            if(!total)return false;
            copy(z,z+n,a);
        }
        return true;
    }
    int cost()const{
        int d=0;for(int i=0;i<n;++i)d+=max(0,pc(b[i])-10);return d;
    }
};
struct Pattern{int c,mask;array<int,16> sign;};
vector<Pattern> P;
int where;
int red[14],blue[10],signs[10],core[15],gap[10];
U out;
G construct(const Pattern& p,int nb){
    G g;g.n=15+nb;
    int a=0,bi=0;
    for(int k=0;k<=15;++k){
        while(bi<nb&&gap[bi]==k){blue[bi]=a++;signs[bi]=p.sign[k];++bi;}
        if(k<15)core[k]=a++;
    }
    int v=core[p.c];
    out=0;
    for(int k=0;k<14;++k){
        red[k]=core[k+(k>=p.c)];
        int r=(k-p.c+14)%14;
        if(p.mask&bit(r))out|=bit(k);
    }
    for(int i=0;i<14;++i)for(int j=i+1;j<14;++j){
        int a=(i-p.c+14)%14,b=(j-p.c+14)%14;
        if(a>b)swap(a,b);
        if(!(p.mask&bit(a))||(p.mask&bit(b)))g.blue(red[i],red[j]);
    }
    for(int j=0;j<nb;++j){
        int x=blue[j];
        g.blue(v,x);
        for(int i=0;i<14;++i){
            bool earlier=(red[i]-v+g.n)%g.n<(x-v+g.n)%g.n;
            if(earlier==bool(signs[j]))g.blue(red[i],x);
        }
    }
    return g;
}
void setup(){
    for(int mask=0;mask<(1<<14);++mask){
        if(pc(mask)!=7)continue;
        bool ok=true;
        for(int t=1;t<=14;++t)if(2*pc(mask&low(t))<t)ok=false;
        if(!ok)continue;
        for(int c=0;c<=14;++c){
            Pattern p{c,mask,{}};
            if(construct(p,0).ap())continue;
            for(int k=0;k<16;++k){
                int sol=-1;gap[0]=k;
                for(int s=0;s<2;++s){
                    p.sign[k]=s;
                    if(!construct(p,1).ap()){
                        if(sol!=-1){cerr<<"ambiguous sign\n";exit(2);}sol=s;
                    }
                }
                p.sign[k]=sol;
            }
            P.push_back(p);
        }
    }
}
using Clock=chrono::steady_clock;
Clock::time_point deadline;
bool stopped;
I total,base[3],singleOK[3],coverOK[3],coverNodes;
struct Opt{U Q,W;int cost;};
vector<U> sub[11];
bool covered(U mask,int d){
    return pc(out&~mask)<=d && pc((low(14)^out)&~mask)<=d;
}
// Distinct blue 7-cliques with the same fourth vertex cannot coexist:
// tested independently over all 3969 possible ordered mergers on
// turn 11. Owners of one clique must lie in one cyclic gap of it.
bool choose(const vector<vector<U>>& options,int h,U cov,int d,
            const vector<U>& rem){
    ++coverNodes;
    if(covered(cov,d))return true;
    if(h==(int)options.size()||!covered(cov|rem[h],d))return false;
    for(U q:options[h])if(choose(options,h+1,cov|q,d,rem))return true;
    return false;
}
void test(const Pattern&p){
    ++total;
    G g=construct(p,10);
    if(core[p.c]!=where){cerr<<"bad placement\n";exit(2);}
    int cost=g.cost();
    if(cost>8||g.ap())return;
    vector<Opt> opts[25];
    int best[3][14]{};
    // For each red w the largest possible class has size at most seven.
    // If even a small class cannot fit, charge its missing slots to
    // the in-budget or out-budget according to the sign of vw.
    for(int nsel=6;nsel>=2;--nsel){
        bool needed=false;
        for(int j=0;j<3;++j)for(int i=0;i<14;++i)if(!best[j][i])needed=true;
        if(!needed)break;
        for(U sel:sub[nsel]){
            U Q=bit(where);
            for(U s=sel;s;s&=s-1)Q|=bit(blue[lo(s)]);
            U owners=0;
            for(int i=0;i<14;++i)if(!(Q&g.b[red[i]]))owners|=bit(i);
            if(!owners)continue;
            if(nsel<6){
                bool useful=false;
                for(U q=owners;q;q&=q-1)for(int j=0;j<3;++j)
                    if(!best[j][lo(q)])useful=true;
                if(!useful)continue;
            }
            G z=g;
            for(U s=Q;s;s&=s-1){int i=lo(s);z.b[i]|=Q^bit(i);}
            int c=z.cost();
            if(c>8||z.ap())continue;
            for(U q=owners;q;q&=q-1){
                int w=lo(q);
                for(int j=0;j<3;++j)if(c<=4+2*j)
                    best[j][w]=max(best[j][w],nsel+1);
            }
            if(nsel==6){
                U s=Q;for(int k=0;k<3;++k)s&=s-1;
                int med=lo(s);
                U gaps[7]{};
                for(U q=owners;q;q&=q-1){
                    int w=lo(q);gaps[pc(Q&low(red[w]))%7]|=bit(w);
                }
                for(U W:gaps)if(W)opts[med].push_back({Q,W,c});
            }
        }
    }
    for(int j=0;j<3;++j){
        int d=j+2;
        if(cost>2*d)continue;
        ++base[j];
        int di=0,doo=0;
        for(int w=0;w<14;++w){
            // A class of size <=2 was not tested, so allow size two.
            int miss=7-max(2,best[j][w]);
            (out&bit(w)?di:doo)+=miss;
        }
        if(max(di,doo)>d)continue;
        ++singleOK[j];
        vector<vector<U>> groups;
        for(auto &o:opts){
            vector<U> ms;
            for(auto q:o)if(q.cost<=2*d)ms.push_back(q.W);
            sort(ms.begin(),ms.end(),[](U a,U b){
                if(pc(a)!=pc(b))return pc(a)>pc(b);return a<b;});
            vector<U> keep;
            for(U x:ms){
                bool sub=false;
                for(U y:keep)if(!(x&~y)){sub=true;break;}
                if(!sub)keep.push_back(x);
            }
            if(!keep.empty())groups.push_back(move(keep));
        }
        sort(groups.begin(),groups.end(),[](auto&a,auto&b){return a.size()<b.size();});
        vector<U> rem(groups.size()+1);
        for(int k=(int)groups.size()-1;k>=0;--k){
            rem[k]=rem[k+1];for(U x:groups[k])rem[k]|=x;
        }
        if(choose(groups,0,0,d,rem))++coverOK[j];
    }
}
void rec(const Pattern&p,int k,int first,int left){
    if(stopped)return;
    if(k==10){
        if(left==where-p.c)test(p);
        if((total&511)==0 && Clock::now()>deadline)stopped=true;
        return;
    }
    for(int g=first;g<=15;++g){
        if(p.sign[g]<0)continue;
        bool l=g<=p.c;
        int need=where-p.c-left;
        if(l&&!need)continue;
        if(!l&&need)continue;
        if(need-int(l)>9-k)continue;
        gap[k]=g;rec(p,k+1,g,left+l);
        if(stopped)return;
    }
}
int main(){
    setup();
    if(P.size()!=188)return 2;
    for(U s=0;s<1024;++s)sub[pc(s)].push_back(s);
    cout<<"profiles "<<P.size()<<", coverage budgets delta=2,3,4"<<endl;
    deadline=Clock::now()+chrono::seconds(250);
    for(int v:{12,13,11,14,10,15,9,16,8,17,7,18,6,19,5,20,4,21,3,22,2,23,1,24,0}){
        where=v;total=coverNodes=0;
        fill(base,base+3,0);fill(singleOK,singleOK+3,0);fill(coverOK,coverOK+3,0);
        for(auto&p:P)if(p.c<=v&&v-p.c<=10){rec(p,0,0,0);if(stopped)break;}
        cout<<"centre "<<v+1<<" exhaustive "<<!stopped<<" signed rows "<<total
            <<" projection/individual-class/joint-cover counts";
        for(int j=0;j<3;++j)cout<<" "<<base[j]<<"/"<<singleOK[j]<<"/"<<coverOK[j];
        cout<<" cover nodes "<<coverNodes<<endl;
        if(stopped)break;
    }
}
'''
with TemporaryDirectory() as td:
    d=Path(td)
    (d/"cover.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-O3","-std=c++17",
                    str(d/"cover.cc"),"-o",str(d/"cover")],check=True)
    subprocess.run([d/"cover"],check=True,timeout=269)
```
