```python
import shutil, subprocess, tempfile
from pathlib import Path

# An exact integer solver using reduced four-way decision diagrams (one
# variable per cell). A cut is a threshold on the sum of an arbitrary subset
# of these variables. Labels share a diagram until a cut distinguishes them.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <unordered_map>
#include <vector>
using namespace std;
using U=unsigned;
using K=unsigned long long;
using V=array<int,5>;
using S=array<short,32>;
using Clock=chrono::steady_clock;
int wt(U x){return __builtin_popcount(x);}
int bit(U x){return __builtin_ctz(x);}
struct Stop{};
struct Mem{};
Clock::time_point deadline;
long long calls=0,allpairs=0,peak=0;

struct Key{
    int i;array<int,4>a;
    bool operator==(const Key& k)const{return i==k.i && a==k.a;}
};
struct Hash{
    size_t operator()(const Key& k)const{
        K h=k.i+1;for(int a:k.a)h=(h^(a+11))*1000000007ull;
        return h^(h>>33);
    }
};
struct DD{
    int s;
    vector<Key> ns;
    unordered_map<Key,int,Hash> uniq;
    unordered_map<K,int> memo;
    unordered_map<K,int> tests;
    DD(int n):s(n){ns.push_back({s,{}});ns.push_back({s,{}});}
    int mk(int i,array<int,4>a){
        if(a[0]==a[1] && a[0]==a[2] && a[0]==a[3])return a[0];
        Key k{i,a};auto it=uniq.find(k);if(it!=uniq.end())return it->second;
        int n=ns.size();peak=max(peak,(long long)n);
        if(n>750000 || memo.size()>3000000)throw Mem{};
        ns.push_back(k);uniq.emplace(k,n);return n;
    }
    int apply(int a,int b,bool either){
        if((++calls&65535)==0 && Clock::now()>deadline)throw Stop{};
        if(a>b)swap(a,b);
        if(a==b)return a;
        if(a==0)return either?b:0;
        if(a==1)return either?1:b;
        K k=(K(a)<<32)|(K(b)<<1)|either;
        auto it=memo.find(k);if(it!=memo.end())return it->second;
        int i=min(ns[a].i,ns[b].i);array<int,4> out;
        for(int d=0;d<4;d++)
            out[d]=apply(ns[a].i==i?ns[a].a[d]:a,ns[b].i==i?ns[b].a[d]:b,either);
        int z=mk(i,out);memo.emplace(k,z);return z;
    }
    int ge(U m,int h){
        if(h<=0)return 1;
        if(3*wt(m)<h)return 0;
        K k=(K(m)<<7)|h;auto it=tests.find(k);if(it!=tests.end())return it->second;
        array<int,4>a;int i=bit(m);
        for(int d=0;d<4;d++)a[d]=ge(m&(m-1),h-d);
        int z=mk(i,a);tests.emplace(k,z);return z;
    }
    int exact(int D){
        vector<int> a(D+1);a[0]=1;
        for(int i=s-1;i>=0;i--){
            vector<int>b(D+1);
            for(int j=0;j<=D;j++){
                array<int,4>c;for(int d=0;d<4;d++)c[d]=d<=j?a[j-d]:0;
                b[j]=mk(i,c);
            }
            a.swap(b);
        }return a[D];
    }
    vector<int> model(int x,int D){
        vector<int>d(s);
        for(int i=0;i<s;i++){
            int t=(D+(s-i)/2)/(s-i);
            int best=-1;
            for(int j=0;j<4;j++)if((ns[x].i!=i || ns[x].a[j]) &&
                (best<0 || abs(j-t)<abs(best-t)))best=j;
            if(best<0)abort();
            if(ns[x].i==i)x=ns[x].a[best];
            d[i]=best;D-=best;
        }
        if(D || x!=1)abort();
        return d;
    }
};

struct Margin{S p;U labels;int type;};
vector<Margin> all;
vector<pair<int,int>> labels;
void gen(){
    for(int a=0;a<5;a++)for(int b=0;b<5;b++)if(a!=b)labels.emplace_back(a,b);
    for(int a=0;a<=24;a++)for(int b=0;b<=24-a;b++)
    for(int c=0;c<=24-a-b;c++)for(int d=0;d<=24-a-b-c;d++){
        V v={a,b,c,d,24-a-b-c-d};U mask=0;int t=-1;
        for(int l=0;l<20;l++){
            auto [x,y]=labels[l];int z=(4-v[x]%4)%4;bool ok=true;
            for(int i=0;i<5;i++){
                int mult=i==x?-1:i==y?-2:1;
                if((v[i]-mult*z)%4){ok=false;break;}
            }
            if(ok){mask|=1u<<l;t=z;}
        }
        if(!mask)continue;
        S p{};for(int m=1;m<32;m++)p[m]=p[m&(m-1)]+v[bit(m)];
        all.push_back({p,mask,t==0?0:t==2?1:2});
    }
}
struct Cut{U m;int h;};
struct Engine{
    int s,D,root;
    array<int,25> idx{};
    U rect[1024];int high[1024],worst[1024];
    vector<int> order[2][20][3];
    array<int,400> domains;
    DD dd;
    Engine(array<int,5>x,int size,int budget):s(size),D(budget),dd(size){
        int n=0;idx.fill(-1);
        for(int i=0;i<5;i++)for(int j=0;j<5;j++)if(x[i]>>j&1)idx[5*i+j]=n++;
        if(n!=s)abort();
        for(int i=0;i<32;i++)for(int j=0;j<32;j++){
            U m=0;
            for(U a=i;a;a&=a-1)for(U b=j;b;b&=b-1){
                int k=idx[5*bit(a)+bit(b)];if(k>=0)m|=1u<<k;
            }
            int k=32*i+j;
            rect[k]=m;high[k]=3*wt(m);worst[k]=max(0,high[k]-D);
        }
        for(int axis=0;axis<2;axis++){
            vector<pair<int,int>> rank;
            for(int k=0;k<(int)all.size();k++){
                int score=0;bool ok=true;
                for(int i=0;i<5;i++){
                    int deg=wt(rect[axis?992+(1<<i):(32<<i)+31]);
                    int a=all[k].p[1<<i];
                    if(a>3*deg){ok=false;break;}
                    score+=abs(a*s-24*deg);
                }
                if(ok)rank.emplace_back(score,k);
            }
            sort(rank.begin(),rank.end());
            for(auto [score,k]:rank)for(U m=all[k].labels;m;m&=m-1)
                order[axis][bit(m)][all[k].type].push_back(k);
        }
        root=dd.exact(D);domains.fill(root);
    }

    bool find(const int* cap,int ri,int ci,int a,int b,int lim,int& r,int& c){
        vector<int> live;
        for(int k:order[0][ri][a]){
            bool ok=true;
            for(int i=1;i<32;i++)if(all[k].p[i]>cap[32*i+31]){ok=false;break;}
            if(ok){live.push_back(k);if((int)live.size()==lim)break;}
        }
        if(live.empty())return false;
        int count=0;
        for(int j:order[1][ci][b]){
            auto &v=all[j].p;bool ok=true;
            for(int m=1;m<32;m++)if(v[m]>cap[992+m]){ok=false;break;}
            if(!ok)continue;
            if(++count>lim)break;
            int ub[32];for(int i=1;i<31;i++){
                int h=cap[32*i+31];
                for(int m=1;m<31;m++)h=min(h,cap[32*i+m]+24-v[m]);
                ub[i]=h;
            }
            for(int k:live){
                bool good=true;
                for(int i=1;i<31;i++)if(all[k].p[i]>ub[i]){good=false;break;}
                if(good){r=k;c=j;return true;}
            }
        }return false;
    }

    bool solve(){
        const int stages[][2]={{0,0},{0,1},{1,0},{1,1},{0,2},{2,0},{1,2},{2,1},{2,2}};
        while(true){
            if(Clock::now()>deadline)throw Stop{};
            int lab=0;while(lab<400 && !domains[lab])++lab;
            if(lab==400)return true;
            auto d=dd.model(domains[lab],D);
            int cap[1024],probe[1024];
            for(int i=0;i<1024;i++){
                int h=high[i];for(U m=rect[i];m;m&=m-1)h-=d[bit(m)];
                cap[i]=h;probe[i]=max(worst[i],h-(D+2)/3);
            }
            int r=-1,c=-1;
            for(auto &ab:stages){
                if(find(worst,lab/20,lab%20,ab[0],ab[1],5,r,c) ||
                   find(probe,lab/20,lab%20,ab[0],ab[1],12,r,c) ||
                   find(cap,lab/20,lab%20,ab[0],ab[1],1000000,r,c))break;
            }
            if(r<0){
                printf("COARSE REMAINDER label=%d,%d row special=(%d,%d) col special=(%d,%d) caps=",
                       lab/20,lab%20,labels[lab/20].first,labels[lab/20].second,
                       labels[lab%20].first,labels[lab%20].second);
                for(int i:idx)printf("%d",i<0?0:3-d[i]);
                printf("\n");return false;
            }
            vector<Cut> cuts,keep;
            for(int i=1;i<32;i++)for(int j=1;j<32;j++){
                int k=32*i+j,n=all[r].p[i]+all[c].p[j]-24;
                if(n>worst[k])cuts.push_back({rect[k],high[k]-n+1});
            }
            sort(cuts.begin(),cuts.end(),[](Cut a,Cut b){
                if(a.h!=b.h)return a.h<b.h;
                if(wt(a.m)!=wt(b.m))return wt(a.m)>wt(b.m);
                return a.m<b.m;
            });
            for(auto x:cuts){
                bool ok=true;for(auto y:keep)if(!(x.m&~y.m)){ok=false;break;}
                if(ok)keep.push_back(x);
            }
            ++allpairs;
            // Intersect before taking the union, to bound intermediate diagrams.
            unordered_map<int,int> changes;
            for(U a=all[r].labels;a;a&=a-1)for(U b=all[c].labels;b;b&=b-1){
                int &node=domains[20*bit(a)+bit(b)];
                if(!node)continue;
                auto it=changes.find(node);
                if(it!=changes.end()){node=it->second;continue;}
                int v=0;
                for(auto x:keep){
                    int g=dd.ge(x.m,x.h),t=dd.apply(node,g,false);
                    v=dd.apply(v,t,true);
                }
                changes.emplace(node,v);node=v;
            }
        }
    }
};

int main(int argc,char**argv){
    deadline=Clock::now()+chrono::seconds(atoi(argv[1]));gen();
    int s,x[5],w,serial;long long closed=0,weight=0,left=0,leftw=0;
    while(scanf("%d%d%d%d%d%d%d%d",&s,&serial,&w,x,x+1,x+2,x+3,x+4)==8){
        if(serial==0)closed=weight=left=leftw=0;
        int D=(7*s-90)/2;
        try{
            Engine e({x[0],x[1],x[2],x[3],x[4]},s,D);
            if(e.solve()){++closed;weight+=w;}
            else{++left;leftw+=w;printf("OPEN graph %d s=%d\n",serial,s);fflush(stdout);}
        }catch(Mem){
            ++left;leftw+=w;printf("DD LIMIT graph %d s=%d\n",serial,s);fflush(stdout);
        }catch(Stop){
            printf("PARTIAL s=%d next=%d closed=%lld labeled_closed=%lld open=%lld labeled_open=%lld pairs=%lld peak=%lld\n",
                   s,serial,closed,weight,left,leftw,allpairs,peak);return 0;
        }
        printf("DONE %d %d %lld %lld %lld %lld %lld %lld\n",s,serial,closed,weight,left,leftw,allpairs,peak);
        fflush(stdout);
    }
}
'''
import itertools, math
from collections import Counter
mp = [tuple(sum(((m>>j)&1)<<i for i,j in enumerate(p)) for m in range(32))
      for p in itertools.permutations(range(5))]
def graphs(s):
    seen=set()
    for x in itertools.combinations_with_replacement(range(32),5):
        if sum(map(int.bit_count,x))!=s or x in seen:continue
        y=tuple(sum(((v>>j)&1)<<i for i,v in enumerate(x)) for j in range(5))
        orb={tuple(sorted(f[i] for i in z)) for f in mp for z in (x,y)}
        seen.update(orb)
        w=sum(120//math.prod(math.factorial(n) for n in Counter(z).values()) for z in orb)
        yield x,w
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/"d.cc").write_text(src)
    subprocess.run([shutil.which("g++") or "clang++","-std=c++17","-O3","-march=native",
                    str(p/"d.cc"),"-o",str(p/"d")],check=True)
    data=[]
    for s in range(16,26):
        g=list(graphs(s))
        assert sum(w for x,w in g)==math.comb(25,s)
        for i,(x,w) in enumerate(g):
            if s==16 and i<19:continue
            data.append(" ".join(map(str,(s,i,w,*x))))
    out=subprocess.check_output([str(p/"d"),"254"],input="\n".join(data)+"\n",text=True)
    lines=out.splitlines()
    for i,line in enumerate(lines):
        if (not line.startswith("DONE") or i==len(lines)-1 or
            not lines[i+1].startswith("DONE "+line.split()[1]+" ")):
            print(line)
```
