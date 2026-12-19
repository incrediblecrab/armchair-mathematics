```python
from itertools import combinations as C
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
from pysat.solvers import Solver

start = monotonic()
E = list(C(range(12), 2))
idx = {p:i+1 for i,p in enumerate(E)}
F = [[idx[a,b], idx[a,c], idx[b,c]] for a,b,c in C(range(12),3)]
F += [[-idx[a,f], -idx[b,f], -idx[b,e], -idx[c,e], -idx[c,d]]
      for a,b,c,d,e,f in C(range(12),6)]
cores = []
with Solver(name="g4", bootstrap_with=F) as s:
    while s.solve():
        m = s.get_model()[:66]
        cores.append(sum(1 << i for i,v in enumerate(m) if v > 0))
        s.add_clause([-v for v in m])
assert Counter(x.bit_count() for x in cores) == {37:30, 38:271}
cores.sort(key=lambda x:(x.bit_count(),x))

# Recompute the named s=26 branch, including *all* allowed 60-edge wings.
# The same core order and the same two marked positions are required in both
# wings. No locality assumption is made about witnesses of global minimality.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using Row=array<int,25>;
using U=uint64_t;
int wt(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return x&-x;}
int ix(int x){return __builtin_ctz((unsigned)x);}
int hi(int x){return 31-__builtin_clz((unsigned)x);}
void edge(Row& B,int a,int b){B[a]|=1<<b; B[b]|=1<<a;}
bool clique(const Row& B,int S,int k){
    if(k==1)return S!=0;
    while(wt(S)>=k){int b=lo(S);S^=b;if(clique(B,S&B[ix(b)],k-1))return true;}
    return false;
}
struct Wing{int t,r;array<int,4> h;};
U key(Wing w){
    sort(w.h.begin(),w.h.begin()+w.r);
    sort(w.h.begin()+w.r,w.h.end());
    U n=w.r;
    for(int h:w.h)n=(n<<12)|h;
    return (n<<12)|w.t;
}
void install(Row& B,const Wing& w,int a){
    for(int i=0;i<5;i++)for(int j=0;j<i;j++)edge(B,a+i,a+j);
    edge(B,a,a+5);
    for(int z=w.t;z;z^=lo(z))edge(B,a+5,ix(z));
    for(int j=0;j<4;j++){
        if(j>=w.r)edge(B,a+5,a+j+1);
        for(int z=w.h[j];z;z^=lo(z))edge(B,a+j+1,ix(z));
    }
}

// D marks prefix positions c with a blue cd to their right. H marks prefix
// positions b already starting a blue b-e-c-d on b<c<d<e. Neighbour masks
// are by *position*, not by label.
bool step(int S,int D,int H,int& D1,int& H1){
    if((S&(S-1))&H)return false;
    int x=S&D;
    D1=D|S; H1=H|(x?(S&((1<<hi(x))-1)):0);
    return true;
}
void audit(){
    for(int m=0;m<32768;m++){
        int z=0,B[6]{};
        for(int i=0;i<6;i++)for(int j=i+1;j<6;j++,z++)
            if((m>>z)&1)B[j]|=1<<i;
        int D=0,H=0;bool ok=true;
        for(int i=0;i<6;i++){int d,h;if(!step(B[i],D,H,d,h)){ok=false;break;}D=d;H=h;}
        bool path=(B[5]&3)==3 && (B[4]&6)==6 && (B[3]&4);
        assert(ok!=path);
    }
}
struct WingOrder{
    const Row& B;const int* gaps;
    int seq[18]{},tw[6]{},nt=0,others=0;
    int nb1[25]{},nb2[25]{},earlier[18]{};
    WingOrder(const Row& b,const int* g):B(b),gaps(g){
        for(int i=12;i<18;i++){
            int closed=B[i]|(1<<i);
            if(closed==(B[12]|(1<<12)))tw[nt++]=i;
            else{
                others|=1<<i;
                for(int j=12;j<i;j++)if(closed==(B[j]|(1<<j)))earlier[i]|=1<<j;
            }
        }
    }
    void toggle(int* nb,int v,int k){
        for(int q=B[v];q;q^=lo(q))nb[ix(q)]^=1<<k;
    }
    bool insert_twins(int p,int n,int t,int D,int H){
        if(p==n&&t==nt)return true;
        for(int mode=0;mode<2;mode++){
            if(mode==0?t==nt:p==n)continue;
            int v=mode==0?tw[t]:seq[p],d,h;
            if(!step(nb2[v],D,H,d,h))continue;
            toggle(nb2,v,p+t);
            bool ok=insert_twins(p+(mode==1),n,t+(mode==0),d,h);
            toggle(nb2,v,p+t);
            if(ok)return true;
        }
        return false;
    }
    bool main_order(int p,int rem,int n,int D,int H){
        if(p==12&&!rem)return insert_twins(0,n,0,0,0);
        int domain=0;
        for(int q=rem;q;q^=lo(q)){
            int v=ix(q),g=gaps[B[v]&4095]>>p;
            if(!g)return false;
            if((g&1)&&!(earlier[v]&rem))domain|=1<<v;
        }
        if(p<12)domain|=1<<p;
        for(int q=domain;q;q^=lo(q)){
            int v=ix(q),d,h;
            if(!step(nb1[v],D,H,d,h))continue;
            seq[n]=v;toggle(nb1,v,n);
            bool ok=main_order(p+(v<12),rem&~(1<<v),n+1,d,h);
            toggle(nb1,v,n);
            if(ok)return true;
        }
        return false;
    }
    bool run(){return main_order(0,others,0,0,0);}
};
struct Stats{
    long long n=0,test[3]{},blocked[3]{},yes[3]{},marked[3]{};
    long long shared[3][3]{},pairs[3][3]{};
    long long slack=0,tight=0,cover=0,ass=0,degree=0,free5=0,mins=0,priv=0;
} stats[2];
struct Search{
    Row T{};int e=0,gap[4096]{},cl[4096]{},partners[12]{};
    vector<int> allowed;
    unordered_set<U> bad;
    vector<Wing> saved;
    vector<int> by[12][12][3];
    Stats* st=nullptr;
    void init(){
        for(int i=0;i<12;i++)e+=wt(T[i]);
        e/=2;st=&stats[e-37];st->n++;
        cl[0]=1;
        for(int s=1;s<4096;s++){
            int b=lo(s),r=s^b;cl[s]=cl[r]&&!(r&~T[ix(b)]);
        }
        for(int i=0;i<12;i++)for(int j=0;j<12;j++)
            if(i!=j && !(T[i]&(1<<j)) && wt(T[i])==6 && wt(T[j])==6 && wt(T[i]&T[j])==2)
                partners[i]|=1<<j;
        // Direct AP6 test through a new vertex in each of the 13 gaps.
        // Each five-set of T forbids a singleton or pair of neighbours.
        int path[5][2]={{0,5},{1,5},{1,4},{2,4},{2,3}};
        for(int g=0;g<=12;g++){
            bool forbid[4096]{};
            for(int s=0;s<4096;s++)if(wt(s)==5){
                int a[6],n=0;
                for(int q=s;q;q^=lo(q)){int v=ix(q);a[n++]=v+(v>=g);}
                a[n]=g;sort(a,a+6);
                bool hit=true;int req=0;
                for(auto& p:path){
                    int x=a[p[0]],y=a[p[1]];
                    if(x==g)req|=1<<(y-1);
                    else if(y==g)req|=1<<x;
                    else if(!(T[x-(x>g)]&(1<<(y-(y>g))))){hit=false;break;}
                }
                if(hit)forbid[req]=true;
            }
            for(int b=1;b<4096;b*=2)for(int s=0;s<4096;s++)
                if(s&b)forbid[s]|=forbid[s^b];
            for(int s=0;s<4096;s++)if(!forbid[s])gap[s]|=1<<g;
        }
        for(int h=0;h<4096;h++)if(gap[h]){
            assert(wt(h)<=42-e);allowed.push_back(h);
        }
        sort(allowed.begin(),allowed.end(),[](int a,int b){
            return wt(a)!=wt(b)?wt(a)<wt(b):a<b;
        });
    }
    bool contains_block(const Wing& w){
        for(int q=w.t;q;q^=lo(q)){Wing v=w;v.t^=lo(q);if(bad.count(key(v)))return true;}
        for(int i=0;i<4;i++){
            for(int q=w.h[i];q;q^=lo(q)){
                Wing v=w;v.h[i]^=lo(q);if(bad.count(key(v)))return true;
            }
            if(i>=w.r){
                Wing v=w;swap(v.h[i],v.h[v.r]);v.r++;if(bad.count(key(v)))return true;
            }
        }
        return false;
    }
    void consider(const Wing& w,int cost){
        int ban=w.h[0]|w.h[1]|w.h[2]|w.h[3],marks[12]{};
        bool any=false;int k=cost-58;
        for(int q=w.t&~ban;q;q^=lo(q)){
            int i=ix(q),r=partners[i]&~(w.t|ban);
            for(int p=r;p;p^=lo(p)){
                int j=ix(p);
                // At 60, the opposite wing MUST be at its minimum e+21:
                // the last sector needs >=9 further blue edges.
                if(k==2&&by[j][i][e+21-58].empty())continue;
                marks[i]|=1<<j;any=true;
            }
        }
        if(!any)return;
        st->test[k]++;
        if(contains_block(w)){
            st->blocked[k]++;bad.insert(key(w));return;
        }
        Row B=T;install(B,w,12);
        WingOrder test(B,gap);
        if(!test.run()){bad.insert(key(w));return;}
        st->yes[k]++;
        int id=saved.size();saved.push_back(w);
        for(int i=0;i<12;i++)for(int q=marks[i];q;q^=lo(q)){
            by[i][ix(q)][k].push_back(id);st->marked[k]++;
        }
    }
    void gen(Wing& w,const vector<int>& red,int j,int first,int need,int cost){
        if(j==4){if(!need)consider(w,cost);return;}
        const vector<int>& L=j<w.r?red:allowed;
        for(int k=first;k<(int)L.size();k++){
            int h=L[k],d=wt(h);if(d>need)break;
            if(j<w.r&&d*(w.r-j)>need)break;
            if(j>=w.r&&d*(4-j)>need)break;
            w.h[j]=h;
            gen(w,red,j+1,j+1==w.r?0:k,need-d,cost);
        }
    }
    void enumerate(int cost){
        for(int t:allowed){
            bool possible=false;
            for(int a=t;a&&!possible;a^=lo(a)){
                int i=ix(a);
                for(int q=partners[i]&~t;q;q^=lo(q))
                    if(cost<60||!by[ix(q)][i][e+21-58].empty()){possible=true;break;}
            }
            if(!possible)continue;
            vector<int> red;
            for(int h:allowed)if(cl[4095&~(h|t)])red.push_back(h);
            if(red.empty())continue;
            for(int r=1;r<=4;r++){
                // r=0 makes the six wing vertices a blue clique.
                int need=cost-e-11-(4-r)-wt(t);
                if(need<r*wt(red.front()))continue;
                Wing w{t,r,{}};gen(w,red,0,0,need,cost);
            }
        }
    }
    bool canonical(const Wing& w,int x){
        for(int a=0;a<4;a++)for(int b=a+1;b<4;b++)
            if((a<w.r)==(b<w.r)&&w.h[a]==w.h[b]&&!(x&(1<<a))&&(x&(1<<b)))return false;
        return true;
    }
    void tight_pair(int i,int j,const Wing& l,const Wing& r){
        st->tight++;
        // No spare edge: the two wing residuals and vertex 24 are red
        // to each other, and 24 has no blue neighbours in T.
        if(!cl[4095&~(l.t|r.t)])return;
        st->cover++;
        Row base=T;install(base,l,12);install(base,r,18);
        edge(base,12,24);edge(base,18,24);
        for(int x=1;x<16;x++)if(canonical(l,x))
        for(int y=1;y<16;y++)if(canonical(r,y)&&(wt(x)-1)*(wt(y)-1)==0){
            Row B=base,R{};
            for(int h=0;h<4;h++){
                if(!(x&(1<<h)))edge(B,24,13+h);
                if(!(y&(1<<h)))edge(B,24,19+h);
                if(x&(1<<h))for(int k=0;k<4;k++)if(y&(1<<k))edge(B,13+h,19+k);
            }
            st->ass++;
            int d6=0,d7=0,sum=0;bool ok=true;
            for(int v=0;v<25;v++){
                int d=wt(B[v]);sum+=d;if(d<6)ok=false;
                if(d==6)d6|=1<<v;if(d==7)d7|=1<<v;
                R[v]=((1<<25)-1)^B[v]^(1<<v);
            }
            assert(sum==180);
            if(!ok)continue;st->degree++;
            if(clique(R,(1<<25)-1,5))continue;st->free5++;
            if(clique(R,d6,4))continue;
            for(int q=d7;q;q^=lo(q))if(clique(R,R[ix(q)]&d6,3)){ok=false;break;}
            if(!ok)continue;st->mins++;
            for(int v=0;v<25&&ok;v++)for(int q=B[v]&((1<<v)-1);q;q^=lo(q))
                if(!clique(R,R[v]&R[ix(q)],3)){ok=false;break;}
            if(ok){
                st->priv++;
                if(st->priv<=8){
                    cout<<"minimal candidate roots "<<i<<" "<<j<<" blue rows";
                    for(int h:B)cout<<" "<<h;cout<<endl;
                }
            }
        }
    }
    void joint(){
        for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)
        for(int a=0;a<3;a++)for(int b=0;b<3;b++){
            const auto& L=by[i][j][a];const auto& R=by[j][i][b];
            int minbudget=58+a+58+b-e+9;
            if(L.empty()||R.empty()||minbudget>90)continue;
            st->shared[a][b]++;st->pairs[a][b]+=(long long)L.size()*R.size();
            if(minbudget<90){st->slack+=(long long)L.size()*R.size();continue;}
            for(int p:L)for(int q:R)tight_pair(i,j,saved[p],saved[q]);
        }
    }
};
void report(int b){
    auto& s=stats[b];
    cout<<"eT="<<37+b<<" core_orders="<<s.n<<endl;
    for(int k=0;k<3;k++)
        cout<<" wing "<<58+k<<": considered="<<s.test[k]<<" blocked_by_smaller="<<s.blocked[k]
            <<" orderable="<<s.yes[k]<<" marked="<<s.marked[k]<<endl;
    for(int a=0;a<3;a++)for(int b2=0;b2<3;b2++)if(116+a+b2-(37+b)+9<=90)
        cout<<" ordered shared T+root pairs at "<<58+a<<"/"<<58+b2<<": "
            <<s.shared[a][b2]<<"; joint wing pairs "<<s.pairs[a][b2]<<endl;
    cout<<"slack_pairs_not_assembled="<<s.slack<<" tight_pairs="<<s.tight<<" cover="<<s.cover
        <<" assemblies="<<s.ass<<" degree="<<s.degree<<" K5free="<<s.free5
        <<" minimum_s="<<s.mins<<" private="<<s.priv<<endl;
}
int main(){
    audit();
    for(int n=0;n<301;n++){
        Search g;for(int i=0;i<12;i++)if(!(cin>>g.T[i]))return 2;
        g.init();
        // Each red-to-u singleton h must have T outside h U t a blue
        // clique of size <=5, so |h|+|t|>=7. With |t|<=42-e<=5
        // and r>=1 this gives eWing>=e+21. Hence no wing can exceed 60.
        for(int c=g.e+21;c<=60;c++)g.enumerate(c);
        g.joint();
        if(n==29)report(0);
        if(n==300)report(1);
    }
}
'''
data = []
for m in cores:
    row = [0]*12
    for p,(i,j) in enumerate(E):
        if m >> p & 1:
            row[i] |= 1 << j
            row[j] |= 1 << i
    data.append(" ".join(map(str,row)))
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"joint")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],input="\n".join(data)+"\n",text=True,check=True,timeout=275)
print("elapsed",round(monotonic()-start,2))
```
