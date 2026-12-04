```python
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

ns = [8205,8213,8200,8199,8202,8212,8201,8204,8198,8194,8196,8203,
      8215,8195,8197,8217,8206,8214,8216,8207,8225,8224,8241,8226,
      8240,8227,8250,8228,8229,8251,8249,8255,8248,8254,8267,8246]

# Enumerate the difference word first. For EACH matching ternary word,
# the two remaining congruences are an ordinary binary subset-sum join.
# This is a joint four-equation test, not a symmetry restriction.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;
struct Rec { U key,pos,neg; };
struct Bin { U key,mask; };
int n,p,h,a,m;
int c[30][4];
int mod(long long x){x%=p;return x<0?x+p:x;}
U key(int x,int y){return U(x)*p+y;}
vector<Rec> ter(int l,int r,int sign){
    vector<Rec> v{{0,0,0}};
    for(int i=l;i<r;i++){
        size_t z=v.size();v.reserve(3*z);
        for(size_t t=0;t<z;t++){
            auto [k,A,B]=v[t]; int x=k/p,y=k%p;
            for(int e:{-1,1})
                v.push_back({key(mod(x+sign*e*c[i][0]),mod(y+sign*e*c[i][1])),
                             A|(e==1?1u<<i:0),B|(e==-1?1u<<i:0)});
        }
    }
    return v;
}
vector<Bin> bin(const vector<int>& v,int l,int r,int sign){
    vector<Bin> out{{0,0}};
    for(int j=l;j<r;j++){
        int i=v[j],z=out.size();out.reserve(2*z);
        for(int t=0;t<z;t++){
            auto [k,M]=out[t];int x=k/p,y=k%p;
            out.push_back({key(mod(x+sign*2*c[i][2]),mod(y+sign*2*c[i][3])),M|(1u<<i)});
        }
    }
    return out;
}
U possible(int dim,int prime,int first,long long limit,bool &finished){
    n=dim;p=prime;h=n-p;a=first;m=h-a+1;
    assert(m>=1&&m<=25&&h<n/2);
    vector<int> inv(h+2,1);
    for(int i=2;i<=h+1;i++)inv[i]=p-(long long)(p/i)*inv[p%i]%p;
    int w=1;
    for(int k=0;k<=h;k++){
        if(k>=a){
            int d=0,s=2, x=mod(2*k-n),z=w;
            for(int j=0;j<4;j++){
                if((n+j)&1)c[k-a][d++]=z;else c[k-a][s++]=z;
                z=mod((long long)z*x);
            }
        }
        w=mod(-(long long)w*(h-k)%p*inv[k+1]);
    }
    auto A=ter(0,m/2,1),B=ter(m/2,m,-1);
    sort(B.begin(),B.end(),[](auto u,auto v){return u.key<v.key;});
    U full=(1u<<m)-1,allow=0;
    finished=true;
    for(auto b:A){
        auto it=lower_bound(B.begin(),B.end(),b.key,[](auto x,U k){return x.key<k;});
        for(;it!=B.end()&&it->key==b.key;it++){
            U pos=b.pos|it->pos,neg=b.neg|it->neg,used=pos|neg;
            // Swapping left/right preserves the earliest occupied radius.
            // If a=0, orient a mismatched endpoint so F(0)=0.
            if(used && (pos&(used&-used)))continue;
            U possibleFirst=used?((used&-used)*2-1):full;
            if(!(possibleFirst&~allow))continue;
            vector<int> free;int sx=0,sy=0;
            for(int i=0;i<m;i++){
                if(used>>i&1){
                    sx=mod(sx+c[i][2]);sy=mod(sy+c[i][3]);
                }else if(a+i!=0)free.push_back(i);
            }
            int t=free.size()/2;
            auto L=bin(free,0,t,1),R=bin(free,t,free.size(),-1);
            limit-=L.size()+R.size();
            if(limit<0){finished=false;return full;}
            sort(R.begin(),R.end(),[](auto u,auto v){return u.key<v.key;});
            for(auto l:L){
                U want=key(mod(int(l.key/p)+sx),mod(int(l.key%p)+sy));
                auto jt=lower_bound(R.begin(),R.end(),want,[](auto x,U k){return x.key<k;});
                for(;jt!=R.end()&&jt->key==want;jt++){
                    U occ=used|l.mask|jt->mask;
                    if(occ)allow|=occ&-occ;
                }
            }
            if(allow==full)return allow;
        }
    }
    return allow;
}
int main(){
    vector<int> primes;
    for(int i=3;i<8300;i+=2){
        bool q=true;for(int j=3;j*j<=i;j+=2)if(i%j==0){q=false;break;}
        if(q)primes.push_back(i);
    }
    while(cin>>n){
        int dim=n,mid=n/2,start=0,limited=0,gaps=0;
        vector<bool> unresolved(mid+1,true);
        for(auto it=primes.rbegin();it!=primes.rend();it++){
            int q=*it;if(q>dim)continue;if(2*q<=dim)break;
            int end=dim-q;
            if(end>=mid)break;
            int lower=max(start,end-21);
            bool complete;
            U yes=possible(dim,q,lower,3000000,complete);
            if(!complete)limited++;
            for(int i=lower;i<=end;i++)if(!(yes>>(i-lower)&1))unresolved[i]=false;
            gaps+=lower-start; start=end+1;
        }
        int count=0,runs=0,longest=0;
        vector<pair<int,int>> sample;
        for(int i=0;i<=mid;){
            if(!unresolved[i]){i++;continue;}
            int j=i;while(j<=mid&&unresolved[j])j++;
            count+=j-i;runs++;longest=max(longest,j-i);
            if(sample.size()<8)sample.emplace_back(i,j-1);
            i=j;
        }
        cout<<dim<<" unresolved "<<count<<" runs "<<runs<<" maxrun "<<longest
            <<" cap-skipped radii "<<gaps<<" work-limited joins "<<limited<<" first";
        for(auto [i,j]:sample)cout<<" "<<i<<":"<<j;
        cout<<endl;
    }
}
'''
with TemporaryDirectory() as td:
    path = Path(td)/"test.cpp"
    path.write_text(src)
    exe = str(Path(td)/"test")
    subprocess.run(["g++","-std=c++17","-O3",str(path),"-o",exe],check=True)
    subprocess.run([exe],input="\n".join(map(str,ns))+"\n",text=True,check=True)
```
