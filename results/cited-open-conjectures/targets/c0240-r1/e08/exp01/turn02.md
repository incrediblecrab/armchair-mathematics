```python
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess

# Let alpha be the maximum size of a base family. For any feasible I,
# take all members of R having a specified bit pattern on B. They agree
# on B, and each is compatible with every member of I. Coordinate-wise
# upward compression converts this agreement family to an intersection
# family of the same size: if a pair loses agreement at coordinate i,
# the unchanged lower state also had its upper mate before compression.
# Thus alpha >= |I| + |R|/2^b, by averaging over the specified pattern.
# A maximum base family has R empty, so the exact optimum requested is
# 2^b * alpha - 2^h. This lets ordinary anchor bounds certify optimum 0
# without the restriction on the number of stars used in turn 1.

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U=uint32_t;
int pc(U x){return __builtin_popcount(x);}
int lb(U x){return __builtin_ctz(x);}
U rot(U x,int i,int h){return ((x<<i)&((1u<<h)-1)) | (x>>(h-i));}
vector<int> bits(U x){
    vector<int> v;
    for(;x;x&=x-1)v.push_back(lb(x));
    return v;
}
vector<U> hosts(U x,int h){
    vector<U> v{x};
    for(int j=1;j<h && rot(x,j,h)!=x;j++)v.push_back(rot(x,j,h));
    return v;
}
bool basis(U x,const vector<U>& c){
    U a[25]={};
    for(;x;x&=x-1){
        U v=c[lb(x)];
        while(v && a[lb(v)]) v^=a[lb(v)];
        if(!v)return false;
        a[lb(v)]=v;
    }
    return true;
}
bool verify(const vector<U>& hh,const vector<U>& c){
    for(U H:hh)if(!basis(H,c))return false;
    return true;
}
vector<vector<U>> cycles(int h,int k){
    vector<vector<U>> out;
    for(U p=(1u<<k)+1;p<(2u<<k);p+=2){
        vector<U> c;
        U x=1;
        for(int i=0;i<h;i++){
            c.push_back(x); x<<=1;
            if(x>>k)x^=p;
        }
        if(x==1)out.push_back(c);
    }
    return out;
}
vector<U> reps(int h,int d){
    U q=1u<<h;
    vector<unsigned char> seen(q);
    vector<U> a;
    int units[24],nu=0;
    for(int u=1;u<h;u++)if(gcd(u,h)==1)units[nu++]=u;
    for(U D=(1u<<d)-1;D<q;){
        if(!seen[D]){
            a.push_back(D);
            for(int j=0;j<nu;j++){
                U e=0;
                for(U t=D;t;t&=t-1)e|=1u<<(lb(t)*units[j]%h);
                U y=e;
                do{seen[y]=1;y=rot(y,1,h);}while(y!=e);
            }
        }
        U l=D&-D,z=D+l;
        D=z|(((D^z)>>2)/l);
    }
    long long expected=1;
    for(int i=1;i<=d;i++)expected=expected*(h-i+1)/i;
    assert(accumulate(seen.begin(),seen.end(),0LL)==expected);
    return a;
}
bool anchor_bound(U D,int h){
    auto H=hosts(D,h);
    int L=H.size(),s=1<<pc(D);
    U at[24]={};
    for(int j=0;j<L;j++)
        for(U z=H[j];z;z&=z-1)at[lb(z)]|=1u<<j;
    vector<U> w(s);
    w[0]=(1u<<L)-1;
    int n=1;
    for(int i:bits(D)){
        for(int j=0;j<n;j++)w[n+j]=w[j]&at[i];
        n*=2;
    }
    int p[25]={};
    for(U z:w){assert(z);p[pc(z)]++;}
    for(int r=2;r<=L;r++)if(p[r]){
        int cap=0;
        for(int t=r;t<=L;t++){
            assert((L*p[t])%t==0);
            cap+=min(L*p[t]/t,r*p[t]-(r==t ? r-1:0));
        }
        if(cap>s)return false;
    }
    return true;
}
mt19937 rng(121226);
bool greedy(U P,int h,vector<U>& col){
    int k=pc(P);
    U K=1u<<k;
    auto H=hosts(P,h);
    int L=H.size();
    vector<int> order=bits(P),other=bits(((1u<<h)-1)^P);
    shuffle(other.begin(),other.end(),rng);
    order.insert(order.end(),other.begin(),other.end());
    U dual[24][13]={};
    int dim[24];
    for(int i=0;i<L;i++){
        dim[i]=k;
        for(int j=0;j<k;j++)dual[i][j]=1u<<j;
    }
    col.assign(h,0);
    for(int z=0;z<h;z++){
        int i=order[z],adj[24],n=0;
        for(int j=0;j<L;j++)if((H[j]>>i)&1)adj[n++]=j;
        U v=0;
        if(z<k)v=1u<<z;
        else{
            U eq[13]={},free=K-1;
            for(int t=0;t<n;t++){
                int j=adj[t];
                if(dim[j]!=1)continue;
                U e=dual[j][0]|K;
                while((e&(K-1)) && eq[lb(e)])e^=eq[lb(e)];
                if(e==K)return false;
                if(e){eq[lb(e)]=e;free^=e&-e;}
            }
            U start=rng()&free,sub=0;
            do{
                U a=start^sub;
                for(int l=k-1;l>=0;l--)
                    if(eq[l] && __builtin_parity(eq[l]&(a|K)))a|=1u<<l;
                bool ok=true;
                for(int t=0;t<n && ok;t++){
                    int j=adj[t];
                    if(dim[j]==1)continue;
                    bool hit=false;
                    for(int l=0;l<dim[j] && !hit;l++)
                        hit=__builtin_parity(a&dual[j][l]);
                    ok=hit;
                }
                if(ok){v=a;break;}
                sub=(sub-free)&free;
            }while(sub);
            if(!v)return false;
        }
        col[i]=v;
        for(int t=0;t<n;t++){
            int j=adj[t],l=0;
            while(l<dim[j] && !__builtin_parity(v&dual[j][l]))l++;
            assert(l<dim[j]);
            U u=dual[j][l];
            dual[j][l]=dual[j][--dim[j]];
            for(l=0;l<dim[j];l++)
                if(__builtin_parity(v&dual[j][l]))dual[j][l]^=u;
        }
    }
    assert(verify(H,col));
    return true;
}
int main(){
    puts("h d reps cyclic anchor arbitrary_basis unresolved max_successful_restarts");
    int totals[5]={};
    for(int h=10;h<=24;h++)for(int d:{9,10})if(d<h){
        int k=min(h-d,d),cy=0,an=0,gr=0,mx=0;
        auto cc=cycles(h,k);
        auto aa=reps(h,d);
        vector<U> left;
        for(U D:aa){
            U P=(k==d? D:((1u<<h)-1)^D);
            auto T=hosts(P,h);
            bool ok=false;
            for(auto& c:cc)if(basis(P,c)){
                assert(verify(T,c));ok=true;break;
            }
            if(ok){cy++;continue;}
            if(anchor_bound(D,h)){an++;continue;}
            vector<U> col;
            for(int trial=1;trial<=250;trial++)if(greedy(P,h,col)){
                mx=max(mx,trial);gr++;ok=true;
                if(gr==1 && h==24){
                    printf("Example h=%d d=%d D=%u P=%u cols=",h,d,D,P);
                    for(U v:col)printf("%u,",v);
                    puts("");
                }
                break;
            }
            if(!ok)left.push_back(D);
        }
        printf("%d %d %zu %d %d %d %zu %d\n",h,d,aa.size(),cy,an,gr,left.size(),mx);
        if(!left.empty()){
            printf("Remaining D masks:");
            for(U D:left)printf(" %u",D);
            puts("");
        }
        totals[0]+=aa.size();totals[1]+=cy;totals[2]+=an;totals[3]+=gr;totals[4]+=left.size();
        fflush(stdout);
    }
    printf("Totals:");for(int z:totals)printf(" %d",z);puts("");
}
'''
with TemporaryDirectory() as td:
    path = Path(td)
    (path/"sweep.cc").write_text(src)
    subprocess.run([shutil.which("c++") or "g++", "-std=c++17", "-O3",
                    str(path/"sweep.cc"), "-o", str(path/"sweep")], check=True)
    subprocess.run([str(path/"sweep")], check=True)
```
