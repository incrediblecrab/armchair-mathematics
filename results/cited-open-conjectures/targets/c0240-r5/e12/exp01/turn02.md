```python
import math
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
using M=uint64_t;
using U=uint32_t;
const M ALL=(1ULL<<39)-1;
const int DEN=1<<19;
int pc(M x){return __builtin_popcountll(x);}
int lo(M x){return __builtin_ctzll(x);}
int hi(M x){return 63-__builtin_clzll(x);}
int parity(U x){return __builtin_parity(x);}
M rot(M x,int t){return ((x<<t)&ALL)|(x>>(39-t));}
int per(M x){return !x?1:rot(x,13)==x?13:rot(x,3)==x?3:39;}
int hn(M x,int p){
    int h=0;
    for(int t=1;t<=p/2;t++)h+=1<<(19-pc(rot(x,t)&~x));
    return 2*h;
}
M neck(M x){M v=x;for(int t=1;t<39;t++)v=min(v,rot(x,t));return v;}
unordered_set<M> seen;
vector<M> items;
int added[5]={};
M labelled[20]={};
void accept(M m,int stage){
    if(pc(m)>19)m^=ALL;
    int p=per(m);
    if((stage && p!=39) || 3*hn(m,p)<=2*DEN || seen.count(neck(m)))return;
    M canon=ALL,old=seen.size();
    for(int u=1;u<39;u++)if(u%3 && u%13){
        M y=0;
        for(M s=m;s;s&=s-1)y|=1ULL<<((lo(s)*u)%39);
        y=neck(y);seen.insert(y);canon=min(canon,y);
    }
    labelled[pc(m)]+=(seen.size()-old)*p;
    items.push_back(canon);added[stage]++;
}
int gap[10];
void unit(int e,int i,int p,int left,M m){
    if(i==e){if(!left && e%p==0)accept(m,1);return;}
    int remaining=e-i-1,lim=gap[i-p];
    for(int v=max(1,left-remaining*gap[0]);v<=min(lim,left-remaining);v++){
        gap[i]=v;
        unit(e,i+1,v==lim?p:i+1,left-v,m|((i%2)?0:((1ULL<<v)-1)<<(39-left)));
    }
}
struct Row{int id,d,k,n;M m[3][13]={};};
int r13(int x,int t){return ((x<<t)&8191)|(x>>(13-t));}
void gcd3(){
    vector<Row> rows;
    for(int a=0;a<8192;a++){
        bool ok=true;for(int t=1;t<13;t++)if(r13(a,t)<a)ok=false;
        if(!ok)continue;
        Row s{};s.n=a && a!=8191?13:1;s.id=a+(s.n==13?8192:0);
        s.k=pc(a);s.d=pc(a&~r13(a,1));
        for(int r=0;r<3;r++)for(int t=0;t<s.n;t++)for(int i=0;i<13;i++)
            if(a>>i&1)s.m[r][t]|=1ULL<<((3*(i+t)+13*r)%39);
        rows.push_back(s);
    }
    sort(rows.begin(),rows.end(),[](auto &a,auto &b){return a.d<b.d;});
    for(auto &a:rows)for(auto &b:rows){
        if(a.d+b.d>5)break;
        if(a.id<b.id)continue;
        for(auto &c:rows){
            int d=a.d+b.d+c.d;
            if(d>5)break;
            if(!d || a.k+b.k+c.k>19)continue;
            array<int,3> f={a.id,b.id,c.id},g={b.id,c.id,a.id},h={c.id,a.id,b.id};
            if(f<g || f<h)continue;
            for(int j=0;j<b.n;j++)for(int t=0;t<c.n;t++)
                accept(a.m[0][0]|b.m[1][j]|c.m[2][t],2);
        }
    }
}
M full[8192]={};
void mixed(int pm,int remain,M m){
    if(!remain){
        int avail=8191^pm;
        for(int s=avail;;s=(s-1)&avail){
            if(pc(m)+3*pc(s)<=19)accept(m|full[s],3);
            if(!s)break;
        }
        return;
    }
    int x=lo(remain);
    for(int z=1;z<=6;z++){
        if(x==0 && z!=1 && z!=3)continue;
        M v=m;for(int h=0;h<3;h++)if(z>>h&1)v|=1ULL<<(x+13*h);
        mixed(pm,remain&(remain-1),v);
    }
}
M advance(M z){M a=z&-z,t=z+a;return t|(((z^t)>>2)/a);}
void enumerate(){
    for(int p:{3,13})for(int a=0;a<(1<<p);a++){
        M m=0;for(int i=0;i<39;i+=p)m|=M(a)<<i;
        accept(m,0);
    }
    for(int e=2;e<=10;e+=2)for(int v=(39+e-1)/e;v<=40-e;v++){
        gap[0]=v;unit(e,1,1,39-v,(1ULL<<v)-1);
    }
    gcd3();
    for(int s=1;s<8192;s++)
        full[s]=full[s&(s-1)]|((1ULL|(1ULL<<13)|(1ULL<<26))<<lo(s));
    mixed(1,1,0);mixed(3,3,0);
    for(int x=2;x<13;x++){int pm=3|(1<<x);mixed(pm,pm,0);}
    M exceptional=0;
    for(int k=1;k<=7;k++){
        M anchored=0;
        for(M z=(1ULL<<(k-1))-1;z<(1ULL<<38);){
            M m=(z<<1)|1;
            if(3*hn(m,per(m))>2*DEN){
                anchored++;
                if(k==7 && pc(rot(m,13)&~m)==4){
                    bool ok=true;
                    for(int t=1;t<=19 && ok;t++)if(t!=13)ok=pc(rot(m,t)&~m)==6;
                    if(ok){exceptional++;accept(m,4);}
                }
            }
            if(!z)break;
            z=advance(z);
        }
        assert(39*anchored==M(k)*labelled[k]);
    }
    cout<<"Independent labelled high-H counts, k=1..7:";
    for(int k=1;k<=7;k++)cout<<" "<<labelled[k];
    cout<<"; exceptional anchored seven-sets "<<exceptional<<endl;
    cout<<"Classes by enumeration branch:";
    for(int a:added)cout<<" "<<a;
    cout<<"; total "<<items.size()<<endl;
    assert(items.size()==29679);
    sort(items.begin(),items.end());
}
int rankmask(M m,const M *col){
    M piv[39]={};int r=0;
    for(;m;m&=m-1){
        M x=col[lo(m)];
        while(x && piv[hi(x)])x^=piv[hi(x)];
        if(x){piv[hi(x)]=x;r++;}
    }
    return r;
}
struct Search{
    M b,tr[39],col[39]={};
    int k,p,deg[39]={},edge[39][39];
    mt19937_64 rng;
    Search(M m):b(m),k(pc(m)),p(per(m)),rng(m){
        for(int t=0;t<39;t++){
            tr[t]=rot(m,t);
            if(t<p)for(M s=tr[t];s;s&=s-1){int i=lo(s);edge[i][deg[i]++]=t;}
        }
    }
    bool equiv3(){
        for(int rep=0;rep<24;rep++){
            int a=rep%3==0?k/2:rep%3==1?(k+1)/3:rng()%(1+k/2);
            M ev=0;for(int j=0;j<a;j++)ev|=1ULL<<(2*j);
            M od=ev<<1;
            for(int i=0;i<13;i++){
                M x=rng()&((1u<<k)-1);
                for(int z=0;z<3;z++){
                    col[i+13*z]=x;
                    x=(x&~(ev|od))|((x&od)>>1)|(((x&ev)<<1)^(x&od));
                }
            }
            bool ok=true;for(int t=0;t<13 && ok;t++)ok=rankmask(tr[t],col)==k;
            if(ok)return true;
        }
        return false;
    }
    bool equiv13(){
        if(k>3 && (k<12 || k>15))return false;
        for(int rep=0;rep<96;rep++){
            for(int r=0;r<3;r++){
                M x=rng()&((1u<<k)-1);
                for(int i=0;i<13;i++){
                    col[(13*r+3*i)%39]=x;
                    if(k>=12)x=(x&~4095ULL)|(((x<<1)&4095)^((x&2048)?4095:0));
                }
            }
            if(rankmask(tr[0],col)==k && rankmask(tr[13],col)==k && rankmask(tr[26],col)==k)return true;
        }
        return false;
    }
    bool greedy(){
        U ker[39][19];int dim[39]={},order[39],n=0;
        U rhs=1u<<k,mask=rhs-1;
        int j=0;
        for(int i=0;i<39;i++)if((b>>i)&1){
            col[i]=1u<<j++;
            for(int t=0;t<p;t++)if(!((tr[t]>>i)&1))ker[t][dim[t]++]=col[i];
        }else order[n++]=i;
        shuffle(order,order+n,rng);
        for(int g=0;g<n;g++){
            int i=order[g],d=deg[i];
            U eq[19]={},fb=mask;
            for(int e=0;e<d;e++){
                int t=edge[i][e];
                if(dim[t]!=1)continue;
                U z=ker[t][0]|rhs;
                while(z&mask){
                    int h=hi(z&mask);
                    if(!eq[h]){eq[h]=z;fb^=1u<<h;break;}
                    z^=eq[h];
                }
                if(z==rhs)return false;
            }
            int nf=pc(fb),limit=nf<=5?1<<nf:48;
            U start=rng()&fb,s=0,x=0;
            bool ok=false;int hit[39];
            for(int trial=0;trial<limit && !ok;trial++){
                x=nf<=5?(s^start):(U(rng())&fb);
                s=(s-fb)&fb;
                for(U h=mask^fb;h;h&=h-1){
                    int l=lo(h);
                    if(parity(eq[l]&x)!=bool(eq[l]&rhs))x|=1u<<l;
                }
                ok=true;
                for(int e=0;e<d;e++){
                    int t=edge[i][e],h=0;
                    while(h<dim[t] && !parity(ker[t][h]&x))h++;
                    if(h==dim[t]){ok=false;break;}
                    hit[e]=h;
                }
            }
            if(!ok)return false;
            col[i]=x;
            for(int e=0;e<d;e++){
                int t=edge[i][e],h=hit[e];
                U v=ker[t][h];ker[t][h]=ker[t][--dim[t]];
                for(int u=0;u<dim[t];u++)if(parity(ker[t][u]&x))ker[t][u]^=v;
            }
        }
        return true;
    }
    static U reduce(U x,const U *piv){
        while(x && piv[hi(x)])x^=piv[hi(x)];
        return x;
    }
    bool repair(int budget){
        const U rhs=1u<<k,mask=rhs-1;
        for(int i=0;i<39;i++)col[i]=rng()&mask;
        int ranks[39],def=0;
        for(int t=0;t<p;t++){ranks[t]=rankmask(tr[t],col);def+=k-ranks[t];}
        for(int step=0;step<budget && def;step++){
            int bad[39],nb=0;
            for(int t=0;t<p;t++)if(ranks[t]<k)bad[nb++]=t;
            M options=tr[bad[rng()%nb]];
            if(rng()%12==0)options=ALL;
            int pick=rng()%pc(options);
            while(pick--)options&=options-1;
            int i=lo(options),d=deg[i],ord[39],base[39],old=0;
            U piv[39][19]={},freebits[39];
            for(int e=0;e<d;e++){
                int t=edge[i][e];U f=mask;
                for(M s=tr[t]^(1ULL<<i);s;s&=s-1){
                    U x=reduce(col[lo(s)],piv[e]);
                    if(x){int h=hi(x);piv[e][h]=x;f^=1u<<h;}
                }
                freebits[e]=f;assert(f);
                base[e]=k-pc(f);old+=ranks[t]-base[e];ord[e]=e;
            }
            U bestx=col[i];int best=-1;
            for(int trial=0;trial<9 && best!=d;trial++){
                shuffle(ord,ord+d,rng);
                U eq[19]={},f=mask;
                for(int j=0;j<d;j++){
                    int e=ord[j];
                    U a=freebits[e],normal;
                    if(!(a&(a-1)))normal=a;
                    else{do{normal=U(rng())&a;}while(!normal);}
                    for(U h=mask^a;h;h&=h-1){
                        int l=lo(h);if(parity(piv[e][l]&normal))normal|=1u<<l;
                    }
                    U z=normal|rhs;
                    while(z&mask){
                        int h=hi(z&mask);
                        if(!eq[h]){eq[h]=z;f^=1u<<h;break;}
                        z^=eq[h];
                    }
                }
                U x=rng()&f;
                for(U h=mask^f;h;h&=h-1){
                    int l=lo(h);if(parity(eq[l]&x)!=bool(eq[l]&rhs))x|=1u<<l;
                }
                int score=0;for(int e=0;e<d;e++)score+=bool(reduce(x,piv[e]));
                if(score>best || (score==best && rng()%3==0)){best=score;bestx=x;}
            }
            if(best<old && rng()%10!=0)continue;
            col[i]=bestx;def+=old-best;
            for(int e=0;e<d;e++)ranks[edge[i][e]]=base[e]+bool(reduce(bestx,piv[e]));
        }
        return def==0;
    }
    void verify(){
        M piv[19]={},words[19]={},dual[39]={};int r=0;
        for(int i=0;i<39;i++){
            assert(col[i]<(1ULL<<k));
            M x=col[i],v=1ULL<<i;
            while(x && piv[hi(x)]){int j=hi(x);x^=piv[j];v^=words[j];}
            if(x){piv[hi(x)]=x;words[hi(x)]=v;}
            else{for(;v;v&=v-1)dual[lo(v)]|=1ULL<<r;r++;}
        }
        assert(r==39-k);
        for(int t=0;t<39;t++){
            assert(rankmask(tr[t],col)==k);
            assert(rankmask(ALL^tr[t],dual)==39-k);
        }
    }
    void example(){
        cout<<"Repair certificate B =";
        for(int i=0;i<39;i++)if(b>>i&1)cout<<" "<<i;
        int h=hn(b,p),g=gcd(h,DEN);
        cout<<"; H="<<h/g<<"/"<<DEN/g<<"; mask="<<b<<"; columns:";
        for(M x:col)cout<<" "<<x;cout<<endl;
    }
};
int main(){
    auto start=chrono::steady_clock::now();
    auto elapsed=[&](){return chrono::duration<double>(chrono::steady_clock::now()-start).count();};
    enumerate();
    int methods[4]={},hist[20]={},rescued[20]={};
    vector<M> failed;
    for(M b:items){
        Search s(b);
        int method=0;
        if(!s.equiv3()){method=1;if(!s.equiv13()){
            method=2;bool ok=false;
            for(int n=0;n<384 && !ok;n++)ok=s.greedy();
            if(!ok){failed.push_back(b);hist[s.k]++;continue;}
        }}
        s.verify();methods[method]++;
    }
    cout<<"Before repair order-3/order-13/greedy: "<<methods[0]<<" "<<methods[1]
        <<" "<<methods[2]<<"; remaining "<<failed.size()<<" in "<<elapsed()<<"s"<<endl;
    bool example=false;
    for(int pass=0;pass<12 && !failed.empty() && elapsed()<260;pass++){
        vector<M> again;
        for(M b:failed){
            if(elapsed()>265){again.push_back(b);continue;}
            Search s(b);s.rng.seed(b+0x9e3779b97f4a7c15ULL*(pass+1));
            if(!s.repair(pass<3?240:800)){again.push_back(b);continue;}
            s.verify();methods[3]++;rescued[s.k]++;
            if(!example){s.example();example=true;}
        }
        failed.swap(again);
        cout<<"Repair pass "<<pass+1<<", remaining "<<failed.size()<<endl;
    }
    cout<<"Repairs by k (closed/initial):";
    for(int k=1;k<=19;k++)if(hist[k])cout<<" "<<k<<":"<<rescued[k]<<"/"<<hist[k];
    cout<<endl;
    cout<<"Unresolved masks ("<<failed.size()<<"):";for(M b:failed)cout<<" "<<b;
    cout<<endl<<"Verified "<<39*(items.size()-failed.size())
        <<" primal and as many dual ranks in "<<elapsed()<<"s"<<endl;
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert compiler
with tempfile.TemporaryDirectory(prefix="rank39-") as tmp:
    cpp, exe = Path(tmp, "rank.cpp"), Path(tmp, "rank")
    cpp.write_text(src)
    subprocess.run([compiler, "-std=c++17", "-O3", "-march=native", str(cpp), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], timeout=279, check=True)

fixed = 0
for u in range(1,39):
    if math.gcd(u,39)!=1:
        continue
    for v in range(39):
        unseen = set(range(39))
        c = 0
        while unseen:
            x = next(iter(unseen))
            c += 1
            while x in unseen:
                unseen.remove(x)
                x = (u*x+v)%39
        fixed += 1 << c
assert fixed % (2*24*39) == 0
total = fixed//(2*24*39)
print("All affine/complement classes:", total, "; H<=2/3:", total-29679)
```
