```python
# Check a succinct UNSAT certificate directly for arbitrary b, not only for
# successor b. The certificate is an invariant for each of the 40 trie depths:
# in an occupied rank-prefix interval I, the nonexempt sources with no upward
# minimum flip in I are exactly {max M(I)} minus the exempt set.
#
# A verifier needs just one local obligation at each occupied two-child split:
# if max M(left) is nonexempt, its reflection must be min M(right). This
# discharges *every* right-child b at once. All other nonexempt left sources
# already have a blocking flip strictly below the cut by the child invariant.
# Count both disjoint blocking rules, with arbitrary-precision pair totals.
import hashlib
import pathlib
import shutil
import subprocess
import tempfile

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
using Wide=unsigned __int128;
constexpr int N=39,H=20;
constexpr U MASK=(U(1)<<N)-1;
void check(bool b,const char*s){if(!b)throw runtime_error(s);}
string dec(Wide z){
    string s;
    do{s.push_back(char('0'+z%10));z/=10;}while(z);
    reverse(s.begin(),s.end());return s;
}
U mix(U x){
    x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);
}
U key(int v,int l,int h){return (U(v)<<58)|(U(l)<<29)|U(h);}
struct Node{int v,l,h;};
struct BDD{
    vector<Node>a;vector<int>tab;
    BDD():tab(256){reset();}
    void reset(){fill(tab.begin(),tab.end(),0);a.resize(2);a[0]=a[1]={N,0,0};}
    int slot(U k)const{
        int p=mix(k)&(tab.size()-1);
        while(int x=tab[p]){
            auto t=a[x];if(key(t.v,t.l,t.h)==k)break;
            p=(p+1)&(tab.size()-1);
        }
        return p;
    }
    int mk(int v,int l,int h){
        if(l==h)return l;
        check(v<a[l].v && v<a[h].v,"BDD order");
        if(a.size()*10>tab.size()*7){
            tab.assign(2*tab.size(),0);
            for(int i=2;i<(int)a.size();i++){auto t=a[i];tab[slot(key(t.v,t.l,t.h))]=i;}
        }
        int p=slot(key(v,l,h));if(tab[p])return tab[p];
        int i=a.size();check(i<(1<<29),"BDD id");
        a.push_back({v,l,h});return tab[p]=i;
    }
    int ch(int x,int v,int b)const{return a[x].v!=v?x:b?a[x].h:a[x].l;}
};
struct Entry{U k=0;int epoch=0,r=0;};
struct Predicate{
    BDD small,big; vector<Entry>memo=vector<Entry>(32768);
    int epoch=0;vector<int>copied;
    using Bits=array<signed char,N>;
    int op(int v,int x,int y){
        if(x==y)return x;
        if(v==63){if(x>y)swap(x,y);if(x==0)return 0;if(x==1)return y;}
        int t=min(small.a[x].v,small.a[y].v);
        if(v<=t)return small.mk(v,small.ch(x,v,0),small.ch(y,v,1));
        U k=key(v,x,y);auto&e=memo[mix(k)&(memo.size()-1)];
        if(e.epoch==epoch && e.k==k)return e.r;
        int l=op(v,small.ch(x,t,0),small.ch(y,t,0));
        int h=op(v,small.ch(x,t,1),small.ch(y,t,1));
        int r=small.mk(t,l,h);e={k,epoch,r};return r;
    }
    int rotation_ge(Bits a,int s,int parity,int q){
        a[s-1]=q;
        int var[N],tie[N],other[N],m=0,r=1;
        for(int i=0;i<N;i++){
            int j=i+s,c=q;if(j>=N){j-=N;c^=parity;}
            int x=a[i],y=a[j];
            if(x>=0 && y>=0){if(x!=(y^c)){r=(x==0);break;}}
            else{
                check(x>=0 || y>=0,"unknown operands");
                int u=x<0?i:j,b=(x<0?y:x)^c;
                var[m]=u;tie[m]=b;other[m++]=x<0?b:(x==0);a[u]=b;
            }
        }
        while(m){--m;int b=tie[m],z=other[m];r=op(var[m],b?z:r,b?r:z);}
        return r;
    }
    int move_to_big(int x){
        if(x<2)return x;if(copied[x]>=0)return copied[x];
        auto t=small.a[x];int l=move_to_big(t.l),h=move_to_big(t.h);
        return copied[x]=big.mk(t.v,l,h);
    }
    int suffix(int pref){
        small.reset();++epoch;Bits a;a.fill(-1);
        for(int i=0;i<H;i++)a[i]=(pref>>(H-1-i))&1;
        int roots[2];
        for(int p=0;p<2;p++){
            a[N-1]=p;int r=1;
            for(int s=1;s<N && r;s++){
                int q=a[s-1],z;
                if(q>=0)z=rotation_ge(a,s,p,q);
                else{int l=rotation_ge(a,s,p,0),h=rotation_ge(a,s,p,1);z=op(s-1,l,h);}
                r=op(63,r,z);
            }
            roots[p]=r;
        }
        int r=op(N-1,roots[0],roots[1]);
        if(!pref){
            int nz=0;for(int j=N-1;j>=H;j--)nz=small.mk(j,nz,1);
            r=op(63,r,nz);
        }
        copied.assign(small.a.size(),-1);return move_to_big(r);
    }
    int build(int d,int pref){
        for(int s=1;s<d;s++){
            int z=d-s,mask=(1<<z)-1;
            if((pref>>s)>((pref&mask)^(((pref>>z)&1)?mask:0)))return 0;
        }
        if(d==H)return suffix(pref);
        int l=build(d+1,2*pref),h=build(d+1,2*pref+1);
        return big.mk(d,l,h);
    }
};
U inverse(U w){for(int s=1;s<64;s*=2)w^=w>>s;return w;}
set<U> exemptions(){
    set<U>E;
    for(int d:{3,13})for(int z=1;z<(1<<d)-1;z++)if(__builtin_parity(z)){
        U w=z*(MASK/((U(1)<<d)-1)),r=inverse(w);
        for(int s=1;s<N;s++){w=((w<<1)&MASK)|(w>>(N-1));r=min(r,inverse(w));}
        E.insert(r);
    }
    return E;
}
struct Info{
    U count,nonex,lo,slack;
    int tail,l,r,d;
};
struct Proof{
    const BDD&g;vector<array<int,2>>E=vector<array<int,2>>(2);
    vector<Info>a={{0,0,0,0,0,0,0,N},{1,1,0,0,1,0,0,N},{1,0,0,0,0,0,0,N}};
    unordered_map<U,int>memo;
    Proof(const BDD&g,const set<U>&ex):g(g){
        for(U t:ex){
            int e=1;
            for(int j=N-1;j>=0;j--){
                int b=(t>>j)&1;
                if(!E[e][b]){int k=E.size();E[e][b]=k;E.push_back({0,0});}
                e=E[e][b];
            }
        }
    }
    int verify(int x,int e,int d){
        if(!x){check(!e,"exemption outside minima");return 0;}
        if(d==N){check(x==1,"terminal");return e?2:1;}
        U k=(U(e)<<35)|(U(x)<<6)|U(d);
        auto it=memo.find(k);if(it!=memo.end())return it->second;
        int l=verify(g.ch(x,d,0),E[e][0],d+1);
        int r=verify(g.ch(x,d,1),E[e][1],d+1);
        auto L=a[l],R=a[r];U half=U(1)<<(N-1-d);
        check(L.count || R.count,"empty nonzero state");
        if(L.tail && R.count)
            check(L.slack==R.lo,"unblocked nonexempt source: certificate rejected");
        Info parent={L.count+R.count,L.nonex+R.nonex,
                     L.count?L.lo:half+R.lo,R.count?R.slack:half+L.slack,
                     R.count?R.tail:L.tail,l,r,d};
        int id=a.size();a.push_back(parent);memo.emplace(k,id);return id;
    }
};
int main(){
    Predicate p;int low=p.build(1,0),root=p.big.mk(0,low,0);
    auto ex=exemptions();check(ex.size()==316,"source enumeration");
    Proof proof(p.big,ex);int id=proof.verify(root,1,0);
    auto&A=proof.a;
    check(A[id].count==14096303342ULL && A[id].nonex+316==A[id].count,"size");
    Wide lower[N+1]={},same[N+1]={},exsrc[N+1]={},all[N+1]={};
    U blocks[N+1]={};vector<U>mult(A.size());mult[id]=1;
    for(int i=(int)A.size()-1;i>=3;i--){
        auto t=A[i],L=A[t.l],R=A[t.r];int k=N-t.d;
        U m=mult[i];mult[t.l]+=m;mult[t.r]+=m;
        if(!L.count || !R.count)continue;
        blocks[k]+=m;Wide factor=Wide(m)*R.count;
        lower[k]+=factor*(L.nonex-L.tail);
        same[k]+=factor*L.tail;
        exsrc[k]+=factor*(L.count-L.nonex);
        all[k]+=factor*L.count;
    }
    Wide X=0,Y=0,Z=0,W=0;U splits=0;
    puts("k two_sided_prefixes blocked_by_lower_flip blocked_by_cut_flip excluded_source all_endpoint_pairs");
    for(int k=1;k<=N;k++){
        check(lower[k]+same[k]+exsrc[k]==all[k],"partition");
        printf("%d %llu %s %s %s %s\n",k,(unsigned long long)blocks[k],
               dec(lower[k]).c_str(),dec(same[k]).c_str(),dec(exsrc[k]).c_str(),dec(all[k]).c_str());
        splits+=blocks[k];X+=lower[k];Y+=same[k];Z+=exsrc[k];W+=all[k];
    }
    Wide ex_above=0;
    for(U t:ex){
        U before=0;int x=id;
        for(int j=N-1;j>=0;j--){
            if((t>>j)&1){before+=A[A[x].l].count;x=A[x].r;}else x=A[x].l;
        }
        check(x==2,"source not accepted as exempt");ex_above+=A[id].count-1-before;
    }
    check(Z==ex_above && W==Wide(A[id].count)*(A[id].count-1)/2,"pair counts");
    check(splits==A[id].count-1,"split count");
    printf("PROOF_STATES %zu MINIMUM_BDD_NODES %zu\n",A.size(),p.big.a.size());
    printf("TOTAL_LOWER %s TOTAL_CUT %s TOTAL_NONEXEMPT %s TOTAL_EXCLUDED %s TOTAL_ALL %s\n",
           dec(X).c_str(),dec(Y).c_str(),dec(X+Y).c_str(),dec(Z).c_str(),dec(W).c_str());
    puts("CERTIFICATE DD39/I[0..39]=MAXIMUM_IF_NONEXEMPT; ALL_39_ARBITRARY_B_CASES_VERIFIED_UNSAT");
}
'''
with tempfile.TemporaryDirectory(prefix="dd39-invariant-") as directory:
    work = pathlib.Path(directory)
    source, exe = work / "verify.cpp", work / "verify"
    source.write_text(src)
    subprocess.run([shutil.which("g++") or shutil.which("clang++"),
                    "-std=c++17", "-O3", str(source), "-o", str(exe)], check=True)
    data = subprocess.check_output([str(exe)], timeout=255)
    print(data.decode(), end="")
    print("CHECKER_SOURCE_SHA256", hashlib.sha256(src.encode()).hexdigest())
    print("PROOF_TRANSCRIPT_SHA256", hashlib.sha256(data).hexdigest())
```
