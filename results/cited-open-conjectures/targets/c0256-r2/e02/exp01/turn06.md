```python
import os, subprocess, tempfile
from pathlib import Path

# Exhaust a rotation-covering gap tree. An internal node can be excluded as
# soon as the sumsets of the ALREADY PRESENT starts put the target below s.
# Use the oriented H pins checked on turn 5; do not assume reversal symmetry.
cpp = r'''
#include <array>
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;
const int NEG=-1000;
const vector<string> pins={"101011","1010101","11001101","101001011","101010011","101100011","1010010101","1010100101","1011000101","1100010101","1100110011","1101000011","10100001101","11001100101","11010000101"};
bool bad[2048];
using A=array<int,4>;
A advance(A a,int f,int g){
    return {max(a[0],a[2]),1+max(a[0],g?NEG:a[2]),max(a[1],a[3]),f?NEG:1+a[1]};
}
struct Entry{int q,inc;};
vector<array<Entry,256>> tab;
void setup(){
    for(auto w:pins){
        int p=stoi(w,nullptr,2);
        for(int x=0;x<2048;x++) if((x&p)==p)bad[x]=1;
    }
    vector<A> v={{0,NEG,NEG,NEG}};
    map<A,int> ids={{v[0],0}};
    for(unsigned j=0;j<v.size();j++){
        array<Entry,256> row;
        for(int code=0;code<256;code++){
            A a=v[j];
            for(int i=0;i<4;i++)a=advance(a,(code>>i)&1,(code>>(4+i))&1);
            int k=*max_element(a.begin(),a.end());
            for(int &x:a)x=x<NEG/2?NEG:x-k;
            auto [it,ins]=ids.emplace(a,v.size());
            if(ins)v.push_back(a);
            row[code]={it->second,k};
        }
        tab.push_back(row);
    }
}
template<int B>struct Bits{
    array<U,B> w{};
    void set(int i){w[i>>6]|=U(1)<<(i&63);}
    bool at(int i)const{return (w[i>>6]>>(i&63))&1;}
    // Insert x before rotation: this explicitly includes x+x.
    void add(int x,Bits &F){
        set(x); int j=x>>6,k=x&63;
        for(int i=0;i<B;i++){
            F.w[(i+j)&(B-1)]|=w[i]<<k;
            if(k)F.w[(i+j+1)&(B-1)]|=w[i]>>(64-k);
        }
    }
};
template<int B>struct Search{
    static constexpr int m=64*B;
    using M=Bits<B>;
    int h,z,D,s,e[100],budget;
    long long nodes=0,small=0,path=0,leaves=0;
    bool open=false,found=false;
    Search(int H,int limit):h(H),z(m-h),D(2*m-3*h),s(15*m/8+1-2*h),budget(limit){}
    int cap(const M&f,const M&g){
        int q=0,val=0;
        // Read m positions starting at residue 2. For endpoint i+2 use
        // distance-1 start i+1 and distance-2 start i. Initial history 00
        // drops cut constraints, so this is a rigorous upper bound.
        for(int t=0;t<B;t++){
            U a=(f.w[t]>>1)|(f.w[(t+1)&(B-1)]<<63), b=g.w[t];
            for(int i=0;i<16;i++,a>>=4,b>>=4){
                auto k=tab[q][(a&15)|((b&15)<<4)];
                q=k.q;val+=k.inc;
            }
        }
        return val;
    }
    void exact(M f,M g){
        leaves++;
        for(int init=0;init<4;init++){
            A a={NEG,NEG,NEG,NEG};a[init]=0;
            array<array<int,4>,m> pred{};
            for(int i=0;i<m;i++){
                A b={NEG,NEG,NEG,NEG};
                for(int p=0;p<4;p++)for(int x=0;x<2;x++){
                    if(x && ((p==3)||((p&1)&&f.at((i+m-1)%m))||
                                      ((p&2)&&g.at((i+m-2)%m))))continue;
                    int q=(2*p+x)&3;
                    if(a[p]+x>b[q]){b[q]=a[p]+x;pred[i][q]=p;}
                }
                a=b;
            }
            if(a[init]>=s){
                string S(m,'0'),H(m,'0');
                for(int i=m-1,q=init;i>=0;i--){S[i]=char('0'+(q&1));q=pred[i][q];}
                int pos=0;
                for(int j=0;j<z;j++){for(int k=1;k<3-e[j];k++)H[pos+k]='1';pos+=3-e[j];}
                for(int i=0,extra=a[init]-s;i<m&&extra;i++)if(S[i]=='1'){S[i]='0';extra--;}
                auto ck=[&](string r){
                    for(int i=0;i<m;i++)assert(!(r[i]=='1'&&r[(i+1)%m]=='1'&&r[(i+2)%m]=='1'));
                };
                ck(H);ck(S);assert(count(H.begin(),H.end(),'1')==h&&count(S.begin(),S.end(),'1')==s);
                for(int d:{1,2})for(int i=0;i<m;i++)for(int j=0;j<m;j++)
                    if(H[i]=='1'&&H[(i+d)%m]=='1'&&H[j]=='1'&&H[(j+d)%m]=='1')
                        assert(S[(i+j)%m]=='0'||S[(i+j+d)%m]=='0');
                printf("PAIR m=%d H=%s S=%s\n",m,H.c_str(),S.c_str());found=true;return;
            }
        }
    }
    void dfs(int j,int pos,int used,int suffix,M t1,M t2,M f,M g){
        if(open||found)return;
        if(++nodes>budget){open=true;return;}
        if(j==z){
            assert(pos==m&&used==D);
            if(e[0]<2&&e[z-1]<2)t2.add(m-1,g);
            if(cap(f,g)>=s)exact(f,g);
            return;
        }
        for(int a=2;a>=0;a--){
            int u=used+a;
            // Cut just after a minimum of the centered cumulative defect:
            // every cyclic gap sequence has at least one such orientation.
            if(u>D||u+2*(z-j-1)<D||u*z<(j+1)*D)continue;
            int w=(suffix<<1)&2047;
            bool ok=true;
            for(int i=0;i<2-a;i++){
                w=((w<<1)|1)&2047;
                if(bad[w])ok=false;
            }
            if(!ok)continue;
            M p=t1,q=t2,F=f,G=g;
            if(a==0)p.add(pos+1,F);
            if(j&&a<2&&e[j-1]<2)q.add(pos-1,G);
            if(j>=9){
                int tri=0;
                for(int i=0;i<B;i++){
                    U t=(F.w[i]>>1)|(F.w[(i+1)&(B-1)]<<63);
                    tri+=__builtin_popcountll(F.w[i]&t&G.w[i]);
                }
                // A fully forbidden triangle holds <=1 rather than <=2.
                if(tri>2*m-3*s){small++;continue;}
                if((j%3)==0 && cap(F,G)<s){path++;continue;}
            }
            e[j]=a;
            dfs(j+1,pos+3-a,u,w,p,q,F,G);
            if(open||found)return;
        }
    }
    void run(){
        dfs(0,0,0,0,{},{},{},{});
        printf("m=%d h=%d s=%d %s nodes=%lld triangleCuts=%lld pathCuts=%lld exactLeaves=%lld\n",
                m,h,s,found?"SAT":open?"BUDGET":"UNSAT",nodes,small,path,leaves);fflush(stdout);
    }
};
int main(){
    setup();
    for(int h=85;h>=81;--h)Search<2>(h,10000000).run();
    for(int h=170;h>=161;--h)Search<4>(h,2500000).run();
}
'''
with tempfile.TemporaryDirectory() as td:
    p=Path(td)
    (p/'try.cpp').write_text(cpp)
    subprocess.run(['g++','-std=c++17','-O3','-march=native',str(p/'try.cpp'),'-o',str(p/'try')],check=True)
    subprocess.run([str(p/'try')],check=True,timeout=265)
```
