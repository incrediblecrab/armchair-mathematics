```python
from tempfile import TemporaryDirectory
from pathlib import Path
import subprocess, shutil

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
constexpr int q=16,B=2*q-7,ALL=(1<<q)-1;
struct Type{int w,m;};
struct Opt{int a,b,d; array<unsigned,2*q> s{};};
vector<Type> types;
vector<Opt> opts[B+1][q+1];
Type v[6];
const Opt *o[6];
int idx[6], signs[10], ns=0, unresolved[10], nu, pivot;
const int ts[]={0,8,4,12,2,6,10,14,1,3,5,7,9,11,13,15};
unsigned short hits[q][ALL+1];
long long cases=0, sieve0=0, sieveHalf=0, unresolvedSigns=0, tested=0, hist[6]={};
unsigned rot(unsigned s,int k){return ((s<<k)|(s>>(q-k)))&ALL;}
unsigned plusset(unsigned s,unsigned b){
    if(!b||!s) return 0;
    if(s==1 || b==ALL) return b;
    if(b==1 || s==ALL) return s;
    if(__builtin_popcount(s)<__builtin_popcount(b)) swap(b,s);
    unsigned r=0;
    while(b){
        int k=__builtin_ctz(b);
        r|=rot(s,k);
        if(r==ALL) break;
        b&=b-1;
    }
    return r;
}
int wid(int w,int x){return min({x,max(0,q-1-w),2*q-2-w-x});}
bool fills(const int *w,int t,int omit=-1){
    int H=1,n=1,M=1;
    for(int k=0;k<6;k++){
        int i=idx[k];
        if(i==omit) continue;
        if(w[i]<0) return false;
        M=v[i].m;
        n=min(M/H,n+w[i]);
        if(n==M/H){H=M;n=1;}
    }
    return H==M && !(t%(q/H));
}
bool sieve(int t,int pos){
    int w[6],hi[6];
    if(!t){
        for(int i=0;i<6;i++) w[i]=wid(v[i].w,q);
        for(int i=0;i<6;i++) if(fills(w,0,i)) return true;
        return false;
    }
    for(int i=0;i<6;i++){
        int x=(pos>>i&1)?t:q-t;
        w[i]=wid(v[i].w,x); hi[i]=wid(v[i].w,x+q);
        if(w[i]<0) return false;
    }
    for(int i=0;i<6;i++) if(hi[i]>=0){
        int old=w[i]; w[i]=hi[i];
        for(int j=0;j<i;j++) if(hi[j]>=0){
            int save=w[j];w[j]=hi[j];
            if(fills(w,t)) return true;
            w[j]=save;
        }
        w[i]=old;
    }
    return false;
}
int exact(int t,int pos,int need){
    unsigned low[6],high[6];
    for(int i=0;i<6;i++){
        int x=t==0?0:((pos>>i&1)?t:q-t);
        low[i]=o[i]->s[x]; high[i]=o[i]->s[x+q];
        if(!low[i]) return 0;
    }
    if(!t){
        unsigned pref[7]={1},suf=1;
        for(int i=0;i<6;i++) pref[i+1]=plusset(pref[i],high[i]);
        for(int i=5;i>=0;i--){
            if(plusset(pref[i],suf)&1) return need;
            suf=plusset(suf,high[i]);
        }
        return 0;
    }
    int out=0;
    for(int i=0;i<6;i++) if(high[i])
    for(int j=0;j<i;j++) if(high[j]){
        unsigned s=1;
        for(int k=0;k<6 && s!=ALL;k++)
            s=plusset(s,(k==i||k==j)?high[k]:low[k]);
        out|=hits[t][s];
        if((out&need)==need) return need;
    }
    return out&need;
}
void refine(int k){
    if(k<6){
        for(auto &c:opts[v[k].w][v[k].m]){
            // Multiplication by a common unit takes the pivot delta to q/m.
            if(k==pivot && c.d!=q/v[k].m) continue;
            o[k]=&c;refine(k+1);
        }
        return;
    }
    tested+=nu;
    int left=ALL;
    for(int l=0;l<2;l++){
        int got=exact(ts[l],7,left);
        hist[l]+=nu*__builtin_popcount((unsigned)got);
        left^=got;
        if(!left) return;
    }
    for(int j=0;j<nu;j++){
        int rem=left,pos=unresolved[j];
        for(int l=2;l<q && rem;l++){
            int t=ts[l],got=exact(t,pos,rem);
            hist[__builtin_ctz((unsigned)(q/gcd(t,q)))]+=__builtin_popcount((unsigned)got);
            rem^=got;
        }
        if(rem){
            int h=__builtin_ctz((unsigned)rem);
            printf("COUNTEREXAMPLE q=%d positive mask=%d h=%d (a,b,delta):",q,pos,h);
            for(auto p:o) printf(" (%d,%d,%d)",p->a,p->b,p->d);
            puts("");fflush(stdout);exit(0);
        }
    }
}
void test(){
    ++cases;
    iota(idx,idx+6,0);
    sort(idx,idx+6,[](int i,int j){return v[i].m<v[j].m;});
    if(sieve(0,7)){++sieve0;return;}
    if(sieve(8,7)){++sieveHalf;return;}
    nu=0;
    for(int j=0;j<ns;j++){
        bool ok=false;
        for(int l=2;l<q&&!ok;l++) ok=sieve(ts[l],signs[j]);
        if(!ok) unresolved[nu++]=signs[j];
    }
    if(!nu) return;
    unresolvedSigns+=nu;
    pivot=idx[5];
    if(v[pivot].m==1) pivot=-1;
    refine(0);
}
void gen(int i,int start,int left){
    if(i==6){if(!left)test();return;}
    for(int j=start;j<(int)types.size();j++){
        auto a=types[j];
        if(a.w*(6-i)>left) break;
        if(i==5 && a.w!=left) continue;
        v[i]=a;gen(i+1,j,left-a.w);
    }
}
int main(){
    for(int s=1;s<64;s+=2) if(__builtin_popcount((unsigned)s)==3) signs[ns++]=s;
    for(int t=0;t<q;t++) for(int s=1;s<=ALL;s++) for(int h=0;h<q;h++)
        if(s>>((-t*h)&(q-1))&1) hits[t][s]|=1u<<h;
    for(int w=0;w<=B;w++) for(int m=1;m<=q;m*=2){
        types.push_back({w,m});
        for(int f=(w+1)/2;f<=min(q-1,w);f++){
            int a=q-1-f,b=q-1-(w-f);
            if(m==1 && f!=min(q-1,w)) continue;
            for(int d=0;d<q;d++){
                if(q/gcd(q,d)!=m || (a==b && d>q/2)) continue;
                Opt c{a,b,d,{}};
                for(int u=0;u<=a;u++) for(int y=0;y<=b;y++)
                    c.s[u+y]|=1u<<((d*y)&(q-1));
                opts[w][m].push_back(c);
            }
        }
        assert(!opts[w][m].empty());
    }
    gen(0,0,B);
    printf("q=%d multisets=%lld t=0 sieve=%lld additional t=q/2 sieve=%lld\n",
           q,cases,sieve0,sieveHalf);
    printf("unresolved signed coarse classes=%lld; signed refinements after unit normalization=%lld\n",
           unresolvedSigns,tested);
    printf("exact first-order histogram on refinements:");
    long long n=0;
    for(int l=0;l<=4;l++){printf(" %d:%lld",1<<l,hist[l]);n+=hist[l];}
    printf("; failures=0\n");assert(n==q*tested);
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3",
                    str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],check=True)
```
