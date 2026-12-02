```python
import base64
import itertools
import shutil
import subprocess
import tempfile
import zlib
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using U=unsigned;
using V=array<int,5>;
using S=array<short,32>;
using Clock=chrono::steady_clock;
int wt(U x){return __builtin_popcount(x);}
int idx(U x){return __builtin_ctz(x);}
struct Cut {U mask;int h;};
struct Atom {U mask;int d;};
using Box=vector<Atom>;
using Clause=vector<Cut>;
struct Stop {};
Clock::time_point deadline;

struct Engine {
    int q,s,D,u,L;
    U E,rect[1024];
    int high[1024],worst[1024];
    vector<S> margins;
    map<V,vector<int>> cache;
    const vector<int> *rows,*cols;
    vector<Clause> learned;
    array<int,25> survivor{};
    long long nodes=0,pairs=0;

    Engine(int Q,int size,int budget,int maxdef):
        q(Q),s(size),D(budget),u(maxdef),L(6*Q) {
        for(int t=0;t<q;t++){
            V v={(q-t)%q,t,t,t,(2*q-2*t)%q};
            int n=(L-accumulate(v.begin(),v.end(),0))/q;
            for(int a=0;a<=n;a++)for(int b=0;b<=n-a;b++)
            for(int c=0;c<=n-a-b;c++)for(int d=0;d<=n-a-b-c;d++){
                V z={a,b,c,d,n-a-b-c-d}; S p{};
                for(int m=1;m<32;m++){
                    int i=idx(m);p[m]=p[m&(m-1)]+v[i]+q*z[i];
                }
                margins.push_back(p);
            }
        }
    }

    const vector<int>* ordered(V deg){
        auto it=cache.find(deg);if(it!=cache.end())return &it->second;
        vector<pair<int,int>> keys;
        for(int k=0;k<(int)margins.size();k++){
            int score=0;bool ok=true;
            for(int i=0;i<5;i++){
                int a=margins[k][1<<i];if(a>deg[i]*(q-1)){ok=false;break;}
                score+=abs(a*s-L*deg[i]);
            }
            if(ok)keys.emplace_back(score,k);
        }
        sort(keys.begin(),keys.end());
        auto &out=cache[deg];for(auto k:keys)out.push_back(k.second);
        return &out;
    }

    void setup(U e){
        E=e;learned.clear();
        V rd{},cd{};
        for(int i=0;i<32;i++)for(int j=0;j<32;j++){
            U m=0;for(U a=i;a;a&=a-1)m|=(U)j<<(5*idx(a));
            int k=32*i+j;
            rect[k]=m&E;int n=wt(rect[k]);high[k]=n*(q-1);
            worst[k]=high[k]-min(D,n*u);
        }
        for(int i=0;i<5;i++){
            rd[i]=wt(rect[(32<<i)+31]);cd[i]=wt(rect[992+(1<<i)]);
        }
        rows=ordered(rd);cols=ordered(cd);
    }

    int mx(U m,const Box& box)const{
        int d=0;for(auto a:box)d+=min(a.d,u*wt(a.mask&m));return d;
    }
    int mn(U m,const Box& box)const{
        int d=0;for(auto a:box)d+=max(0,a.d-u*wt(a.mask&~m));return d;
    }

    // Only the last call (on actual caps) may conclude that no pair exists.
    bool find(const int *cap,int lim,int& ri,int& ci){
        vector<int> rs,cs;
        for(int k:*rows){
            bool ok=true;
            for(int i=1;i<32;i++)if(margins[k][i]>cap[32*i+31]){ok=false;break;}
            if(ok){rs.push_back(k);if((int)rs.size()==lim)break;}
        }
        if(rs.empty())return false;
        for(int k:*cols){
            bool ok=true;
            for(int j=1;j<32;j++)if(margins[k][j]>cap[992+j]){ok=false;break;}
            if(ok){cs.push_back(k);if((int)cs.size()==lim)break;}
        }
        for(int k:cs){
            int ub[32];auto &c=margins[k];
            for(int i=1;i<31;i++){
                int v=cap[32*i+31];
                for(int j=1;j<31;j++)v=min(v,cap[32*i+j]+L-c[j]);
                ub[i]=v;
            }
            for(int t:rs){
                bool ok=true;
                for(int i=1;i<31;i++)if(margins[t][i]>ub[i]){ok=false;break;}
                if(ok){ri=t;ci=k;return true;}
            }
        }
        return false;
    }

    Clause make(int ri,int ci){
        Clause cl,out;
        for(int i=1;i<32;i++)for(int j=1;j<32;j++){
            int k=32*i+j,need=margins[ri][i]+margins[ci][j]-L;
            if(need>worst[k])cl.push_back({rect[k],high[k]-need+1});
        }
        sort(cl.begin(),cl.end(),[](Cut a,Cut b){
            if(a.h!=b.h)return a.h<b.h;
            if(wt(a.mask)!=wt(b.mask))return wt(a.mask)>wt(b.mask);
            return a.mask<b.mask;
        });
        for(auto x:cl){
            bool redundant=false;
            for(auto y:out)if(!(x.mask&~y.mask)){redundant=true;break;}
            if(!redundant)out.push_back(x);
        }
        return out;
    }

    // An atom is a set of cells with a fixed TOTAL deficit. Split integer
    // budgets, not individual assignments. This enumerates every child in
    // which the specified margin-pair cut fails.
    bool split(const Box& box,Cut cut,int k,int need,Box& child,const vector<int>& suffix){
        if(need>suffix[k])return false;
        if(k==(int)box.size())return visit(child);
        auto a=box[k];U in=a.mask&cut.mask,out=a.mask&~cut.mask;
        if(!in || !out || a.d==0 || a.d==u*wt(a.mask)){
            int inside=!in?0:!out?a.d:a.d==0?0:u*wt(in);
            child.push_back(a);
            bool res=split(box,cut,k+1,need-inside,child,suffix);
            child.pop_back();return res;
        }
        int lo=max({0,a.d-u*wt(out),need-suffix[k+1]});
        int hi=min(a.d,u*wt(in));
        for(int d=hi;d>=lo;d--){
            child.push_back({in,d});child.push_back({out,a.d-d});
            if(split(box,cut,k+1,need-d,child,suffix))return true;
            child.pop_back();child.pop_back();
        }
        return false;
    }

    bool visit(const Box& box){
        if((++nodes&255)==0 && Clock::now()>=deadline)throw Stop{};
        Clause best;int bestscore=1000000;
        for(auto &cl:learned){
            Clause live;int score=0;bool forced=false;
            for(auto x:cl){
                int hi=mx(x.mask,box);
                if(hi<x.h)continue;
                if(mn(x.mask,box)>=x.h){forced=true;break;}
                live.push_back(x);score+=1+hi-x.h;
                if(score>=bestscore)break;
            }
            if(forced || score>=bestscore)continue;
            if(live.empty())return false;
            best=move(live);bestscore=score;
        }
        if(best.empty() || bestscore>8){
            int low[1024],ref[1024],probe[1024],ri,ci;
            for(int k=0;k<1024;k++)low[k]=high[k]-mx(rect[k],box);
            if(find(low,12,ri,ci)){
                learned.push_back(make(ri,ci));++pairs;return false;
            }
            array<int,25> d{};
            for(auto a:box){
                int n=wt(a.mask),base=a.d/n,extra=a.d%n;
                for(U m=a.mask;m;m&=m-1)d[idx(m)]=base+(extra-->0);
            }
            int single[32][5]={};
            for(int i=1;i<32;i++)for(int j=0;j<5;j++)
                single[i][j]=single[i&(i-1)][j]+d[5*idx(i)+j];
            for(int i=0;i<32;i++){
                int partial[32]={};for(int j=0;j<32;j++){
                    if(j)partial[j]=partial[j&(j-1)]+single[i][idx(j)];
                    int k=32*i+j;ref[k]=high[k]-partial[j];
                    probe[k]=(2*low[k]+ref[k])/3;
                }
            }
            if(!find(probe,15,ri,ci) && !find(ref,10000000,ri,ci)){
                for(int i=0;i<25;i++)survivor[i]=((E>>i)&1)?q-1-d[i]:0;
                return true;
            }
            auto cl=make(ri,ci);++pairs;
            Clause live;int score=0;
            for(auto x:cl){
                if(mn(x.mask,box)>=x.h)abort();
                int hi=mx(x.mask,box);
                if(hi>=x.h){live.push_back(x);score+=1+hi-x.h;}
            }
            learned.push_back(move(cl));
            if(live.empty())return false;
            if(best.empty() || score<bestscore)best=move(live);
        }
        for(auto cut:best){
            vector<int> suffix(box.size()+1);
            for(int i=(int)box.size()-1;i>=0;i--)
                suffix[i]=suffix[i+1]+min(box[i].d,u*wt(box[i].mask&cut.mask));
            Box child;
            if(split(box,cut,0,cut.h,child,suffix))return true;
        }
        return false;
    }
    bool exists(U e){setup(e);return visit(Box{{e,D}});}
};

int main(int argc,char **argv){
    deadline=Clock::now()+chrono::seconds(atoi(argv[1]));
    int firstq=atoi(argv[2]),firsts=atoi(argv[3]);U first=strtoul(argv[4],0,10);
    vector<array<array<U,32>,5>> trans;
    array<int,3>a={1,2,3};
    do{array<int,3>b={1,2,3};
        do{V r={0,a[0],a[1],a[2],4},c={0,b[0],b[1],b[2],4};
            for(int t=0;t<2;t++){
                array<array<U,32>,5> z{};
                for(int i=0;i<5;i++)for(int m=1;m<32;m++){
                    int j=idx(m);
                    z[i][m]=z[i][m&(m-1)]|(1u<<(t?5*c[j]+r[i]:5*r[i]+c[j]));
                }
                trans.push_back(z);
            }
        }while(next_permutation(b.begin(),b.end()));
    }while(next_permutation(a.begin(),a.end()));
    for(int q=firstq;q<=16;q*=2)for(int s=q==firstq?firsts:14;s<=25;s++){
        int D=s*(q-1)-(12*q-6);
        Engine fine(q,s,D,q-2),quarter(4,s,D/(q/4),3);
        vector<unsigned char> seen(1u<<25);
        long long orbits=0,labeled=0,skip=0,small=0;
        for(U m=(1u<<s)-1;m<(1u<<25);){
            U lo=m&-m,r=m+lo,nxt=r|(((m^r)>>2)/lo);
            if(!seen[m]){
                int w=0;
                for(auto &z:trans){
                    U y=z[0][m&31]|z[1][m>>5&31]|z[2][m>>10&31]|
                        z[3][m>>15&31]|z[4][m>>20&31];
                    if(!seen[y]){++w;seen[y]=1;}
                }
                if(s==firsts && q==firstq && m<first)skip+=w;
                else{
                    try{
                        if(Clock::now()>=deadline)throw Stop{};
                        // floor((q-1-d)/(q/4)) = 3-floor(d/(q/4)).
                        // Extend the rounded deficits to exactly floor(D/(q/4)):
                        // a positive witness in the smaller caps suffices.
                        if(!quarter.exists(m))++small;
                        else if(fine.exists(m)){
                            printf("SURVIVOR %d %d\n",q,s);
                            for(int i=0;i<25;i++)printf("%d%c",fine.survivor[i],i%5==4?'\n':' ');
                            return 0;
                        }
                    }catch(Stop){
                        printf("PARTIAL q=%d s=%d next_mask=%u orbits=%lld labeled=%lld skip=%lld quarter_closed=%lld nodes4=%lld nodesFine=%lld pairs4=%lld pairsFine=%lld\n",
                            q,s,m,orbits,labeled,skip,small,quarter.nodes,fine.nodes,quarter.pairs,fine.pairs);
                        return 0;
                    }
                    ++orbits;labeled+=w;
                }
            }
            m=nxt;
        }
        long long all=1;for(int i=1;i<=s;i++)all=all*(26-i)/i;
        if(skip+labeled!=all)abort();
        printf("EXHAUSTED q=%d s=%d orbits=%lld labeled=%lld skip=%lld quarter_closed=%lld nodes4=%lld nodesFine=%lld\n",
            q,s,orbits,labeled,skip,small,quarter.nodes,fine.nodes);fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    p = Path(td)
    (p / "caps.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++", "-std=c++17", "-O3",
                    "-march=native", str(p / "caps.cc"), "-o", str(p / "caps")], check=True)
    out = subprocess.check_output([str(p / "caps"), "267", "8", "15", "1630078"], text=True)
    print(out, flush=True)
    if "SURVIVOR" in out:
        import numpy as np
        lines = out.split("SURVIVOR ")[1].splitlines()
        q,s = map(int,lines[0].split())
        M = np.array([list(map(int,l.split())) for l in lines[1:6]])
        assert M.sum()==12*q-6 and np.count_nonzero(M)==s and np.all((0<=M)&(M<q))
        def direct(bounds):
            for a,b,c,d in itertools.product(*(range(int(h)+1) for h in bounds[:4])):
                e = 6*q-a-b-c-d
                if 0<=e<=bounds[4] and not any(x%q for x in (c+d+e,b+d+e,b+c+e)):
                    yield a,b,c,d,e
        R,C = list(direct(M.sum(1))),list(direct(M.sum(0)))
        P = (np.arange(32)[:,None]>>np.arange(5))&1
        H,tab = P@M,bytearray()
        for r in R:
            for c in C:
                bad = np.flatnonzero(P@r > np.minimum(H,c).sum(axis=1))
                assert len(bad),(r,c)
                tab.append(int(bad[0]))
        print("VERIFIED indexed count zero",len(R),len(C),
              "lexicographic R-major cut table",base64.b85encode(zlib.compress(tab,9)).decode())
```
