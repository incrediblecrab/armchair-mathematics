```python
from pathlib import Path
import hashlib, subprocess

work = Path("/tmp/threehub-jrqgb_oy")
data = (work / "disks.bin").read_bytes()
assert hashlib.sha256(data).hexdigest() == "5b4d23dd36841eb7b25ffa5d20f47bb22f63a81019dac3f28ad243cb9086d72c"
words = """01010232 01012023 01012032 01012323 01020132 01021032 01023032 01023132
01201232 01202132 01203132 01203232 01210202 01210203 01210232 01210302
01210303 01212032 01212302 01212303 01213032 01213202 01213203 01213232
01230102 01230103 01230202 01230203 01231202 01231203 01232102 01232103""".split()
assert len(set(words)) == 32
(work / "words.txt").write_text("\n".join(words) + "\n")
src = r'''
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
using namespace std;
using Bits = uint64_t;
static unsigned char deficient[2048][2048];
static Bits sub[64];
static long long hist[4][33], diskmin[4][33], sole[4][32];
struct Example { int count=33, mark=0; string faces, words; } ex[4];
int main(){
    ifstream wf("words.txt");
    string words[32];
    for(int w=0;w<32;w++){
        wf>>words[w]; assert(words[w].size()==8);
        for(int h=0;h<64;h++){
            int t=64*w+h, color[11], seen[2048]{};
            for(int j=0;j<8;j++) color[j]=words[w][j]-'0';
            for(int j=0;j<3;j++) color[8+j]=(h>>(2*j))&3;
            for(int m=1;m<2048;m++){
                seen[m]=seen[m&(m-1)] | (1<<color[__builtin_ctz(m)]);
                deficient[m][t]=__builtin_popcount((unsigned)seen[m])<3;
            }
        }
    }
    for(int r=0;r<64;r++) for(int m=r;;m=(m-1)&r){
        sub[r] |= Bits(1)<<m;
        if(!m) break;
    }
    ifstream in("disks.bin",ios::binary);
    char row[37]; int nd[4]{};
    while(in.read(row,37)){
        int p=row[0]; assert(p>=1 && p<=3); nd[p]++;
        int nb[11]{}, inc[3]{}, fm[12]{};
        uint16_t rain[2048]{};
        for(int i=0;i<12;i++){
            int m=0;
            for(int j=0;j<3;j++) m |= 1<<row[1+3*i+j];
            assert(__builtin_popcount((unsigned)m)==3);
            fm[i]=m;
            for(int v=0;v<11;v++) if(m&(1<<v)){
                nb[v] |= m^(1<<v);
                if(v>=8) inc[v-8] |= 1<<i;
            }
            for(int t=0;t<2048;t++) rain[t] |= (1-deficient[m][t])<<i;
        }
        for(int v=8;v<11;v++) assert(__builtin_popcount((unsigned)nb[v])>=3);
        // Bit lo of ok[d][hi] says marking 64*hi+lo touches all hubs in d.
        Bits ok[8][64];
        for(int hi=0;hi<64;hi++){
            Bits hit[3];
            for(int j=0;j<3;j++)
                hit[j]=((inc[j]>>6)&hi) ? ~Bits(0) : ~sub[63^(inc[j]&63)];
            ok[0][hi]=~Bits(0);
            for(int d=1;d<8;d++) ok[d][hi]=ok[d&(d-1)][hi]&hit[__builtin_ctz(d)];
        }
        Bits wc[32][64]{};
        for(int t=0;t<2048;t++){
            int d=deficient[nb[8]][t] | (deficient[nb[9]][t]<<1) | (deficient[nb[10]][t]<<2);
            int hi=rain[t]>>6;
            Bits low=sub[rain[t]&63];
            for(int b=hi;;b=(b-1)&hi){
                wc[t>>6][b] |= low & ok[d][b];
                if(!b) break;
            }
        }
        int dm=33;
        for(int b=0;b<64;b++){
            Bits plane[6]{};
            for(int w=0;w<32;w++){
                Bits carry=wc[w][b];
                for(int k=0;carry;k++){
                    assert(k<6);
                    Bits next=plane[k]&carry; plane[k]^=carry; carry=next;
                }
            }
            Bits group[64]; group[0]=~Bits(0);
            for(int k=0;k<6;k++) for(int i=0;i<(1<<k);i++){
                group[i+(1<<k)]=group[i]&plane[k];
                group[i]&=~plane[k];
            }
            Bits accounted=0;
            for(int i=0;i<=32;i++) if(group[i]){
                assert(!(accounted&group[i])); accounted|=group[i];
                hist[p][i]+=__builtin_popcountll(group[i]); dm=min(dm,i);
                if(i<ex[p].count){
                    int j=__builtin_ctzll(group[i]);
                    Example e; e.count=i; e.mark=64*b+j;
                    for(int k=0;k<12;k++){
                        if(k) e.faces+=" ";
                        for(int l=0;l<3;l++) e.faces+="0123456789a"[int(row[1+3*k+l])];
                    }
                    int check=0;
                    for(int w=0;w<32;w++) if((wc[w][b]>>j)&1){
                        e.words+=" "+words[w]; check++;
                    }
                    assert(check==i); ex[p]=e;
                }
            }
            assert(accounted==~Bits(0));
            if(group[1]) for(int w=0;w<32;w++) sole[p][w]+=__builtin_popcountll(group[1]&wc[w][b]);
        }
        diskmin[p][dm]++;
    }
    assert(in.eof() && in.gcount()==0);
    ofstream samples("examples.txt");
    for(int p=1;p<=3;p++){
        long long pairs=0, sumsole=0;
        for(auto n:hist[p]) pairs+=n;
        for(auto n:sole[p]) sumsole+=n;
        assert(pairs==4096LL*nd[p] && sumsole==hist[p][1]);
        cout<<"hub edges "<<p<<" disks "<<nd[p]<<" pairs "<<pairs<<" uncovered "<<hist[p][0]<<"\n";
        cout<<"number of pairs by surviving word count 0..32:";
        for(auto n:hist[p]) cout<<" "<<n;
        cout<<"\nminimum surviving words per disk (min:disks):";
        for(int i=0;i<=32;i++) if(diskmin[p][i]) cout<<" "<<i<<":"<<diskmin[p][i];
        cout<<"\nsole survivor counts in word order:";
        for(auto n:sole[p]) cout<<" "<<n;
        cout<<"\nexample: faces "<<ex[p].faces<<"; mark mask "<<ex[p].mark<<"; survivors"<<ex[p].words<<"\n";
        samples<<p<<" "<<ex[p].count<<" "<<ex[p].mark<<" "<<ex[p].faces<<ex[p].words<<"\n";
    }
    assert(nd[1]==13266 && nd[2]==10549 && nd[3]==7084 && samples.good());
}
'''
(work / "cover.cpp").write_text(src)
subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "cover.cpp", "-o", "cover"],
               cwd=work, check=True)
subprocess.run(["./cover"], cwd=work, check=True, timeout=260)
```
