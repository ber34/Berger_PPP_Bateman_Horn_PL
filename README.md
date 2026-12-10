# Trójki PPP i specjalne P₂ pod hipotezą Batemana–Horna / PPP triples and special P₂ under Bateman–Horn

> **GitHub Pages:** [Polski](https://ber34.github.io/Berger_PPP_Bateman_Horn_PL/pl.html) · [English](https://ber34.github.io/Berger_PPP_Bateman_Horn_PL/en.html) — abstrakty, cytowanie i formalizacja Lean 4 / abstracts, citation, and Lean 4 formalization.
> **Zenodo — rekord zbiorczy / collection record:** [10.5281/zenodo.24939049](https://doi.org/10.5281/zenodo.24939049).

**Adam Berger** · [Polski](#polski) · [English](#english)

> **Dowód warunkowy / Conditional proof.** Wnioski o nieskończoności i o trafieniu w każdym dostatecznie późnym oknie wymagają odpowiedniej postaci hipotezy Batemana–Horna (BH). Lean sprawdza te implikacje wraz z ich jawnymi przesłankami, nie dowodzi samej hipotezy. / Infinitude and hits in every sufficiently late window rely on the relevant Bateman–Horn instance. Lean checks the implications with their stated assumptions; it does not prove the conjecture.

## Polski

### Co znajduje się w repozytorium?

| Plik | Zawartość |
|---|---|
| [`Berger_PPP_Bateman_Horn_PL.pdf`](Berger_PPP_Bateman_Horn_PL.pdf) | Artykuł po polsku: Stany PPP, specjalne prawe semipierwsze, okna CRT i kompensacja CL pod hipotezą Batemana–Horna. |
| [`Berger_PPP_Bateman_Horn_EN.pdf`](Berger_PPP_Bateman_Horn_EN.pdf) | Artykuł po angielsku: Stany PPP, specjalne prawe semipierwsze, okna CRT i kompensacja CL pod hipotezą Batemana–Horna. |
| [`PPP_Bateman_Horn_PL.lean`](PPP_Bateman_Horn_PL.lean) | Formalizacja w Lean 4 z polskimi komentarzami. |
| [`PPP_Bateman_Horn_EN.lean`](PPP_Bateman_Horn_EN.lean) | Formalizacja w Lean 4 z angielskimi komentarzami. |

Dla $m\ge1$ rozważamy $L=6m-1$, $C=12m^2-1$ i $R=6m+1$. Niech $N=3C$, a $Q=LR=N+2$. **PPP** oznacza, że wszystkie trzy wartości są pierwsze. Wówczas $N$ i $Q$ są półpierwsze, a $(L,R)$ jest parą bliźniaczą. Do **specjalnego prawego P₂** wystarcza pierwszość ramion; gdy środek jest złożony, otrzymujemy **PCP**, nie PPP. Półpierwsza ma dokładnie dwa czynniki pierwsze liczone z krotnością.

### Punkt 13 — łańcuch wniosków

[Wnioski matematyczne w polskim PDF-ie](Berger_PPP_Bateman_Horn_PL.pdf#page=13), po równaniu (13.1):

**BH dla trzech form ⇒ nieskończenie wiele PPP ⇔ nieskończenie wiele specjalnych par P₂P₂ ⇒ nieskończenie wiele prawych specjalnych P₂ ⇔ nieskończenie wiele par bliźniaczych.**

**Osobna droga:** BH dla dwóch ramion ⇒ nieskończenie wiele prawych specjalnych P₂ ⇒ nieskończenie wiele par bliźniaczych. Nie wymaga pierwszości środka.

Przejścia od BH do nieskończoności są warunkowe. Dalsze strzałki i równoważności wynikają z arytmetyki konstrukcji. W ostatniej równoważności wyjątek $(3,5)$ nie wpływa na nieskończoność; pozostałe bliźniaki mają postać $(6m-1,6m+1)$. Z pierwszych ramion nie wynika pierwszość $C$.

### Okna, kompensacja CL i Lean

Wersja całkowita okna to $a<m\le W(a)$, gdzie $W(a)=\lfloor\sqrt{3a^2+a}\rfloor$. Twierdzenia warunkowe dotyczą tych okien o długości porównywalnej z $a$, nie dowolnych krótkich przedziałów. Pod przesłankami analitycznymi z pracy licznik $N_P(a)$ i składnik główny CRT $M_0(a)$ spełniają $N_P(a)/M_0(a)\to e^{3\gamma}/8$. Lemat CL przenosi to na dodatniość licznika w każdym dostatecznie późnym oknie. Nie daje uniwersalnej granicy empirycznej dla wszystkich okien.

| Deklaracja Lean | Zakres |
|---|---|
| `ppp_iff_special_p2p2`, `right_p2_iff` | Równoważności dla ustalonego $m\ge1$, bez BH. |
| `BH_PPP_windows`, `BH_right_windows` | Lokalizacja pod odpowiednią postacią BH, przy $S>0$ i `WindowScale` dla danej liczby form. |
| `CL_locates_PPP` | Lokalizacja przez kompensację CL: dodatkowo `MertensInputs` i $0<\delta<e^{3\gamma}/8$. |

**Weryfikacja:** [Lean PL](PPP_Bateman_Horn_PL.lean) i [Lean EN](PPP_Bateman_Horn_EN.lean) ponownie skompilowano w **Lean 4.37.0-rc2**, Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`. Oba przebiegi: kod wyjścia 0, bez ostrzeżeń, po 27 raportów aksjomatów (`propext`, `Classical.choice`, `Quot.sound`), bez `sorryAx`. Jawne przesłanki analityczne pozostają w sygnaturach. [PDF PL](Berger_PPP_Bateman_Horn_PL.pdf) i [PDF EN](Berger_PPP_Bateman_Horn_EN.pdf) zawierają pełny opis; w tym zestawie nie ma osobnych skryptów ani CSV.

### Przykłady skończone i wykresy

Poniższe liczności odtworzono, sprawdzając pierwszość przez dzielenie próbne. To weryfikacja trzech okien, nie dowód asymptotyki.

| Początek $a$ | Koniec $W(a)$ | Prawe specjalne P₂ | PPP | Pierwsze $m$ z PPP |
|---:|---:|---:|---:|---:|
| 20 | 34 | 5 | 2 | 25 |
| 100 | 173 | 10 | 3 | 107 |
| 100012 | 173226 | 3131 | 462 | 100067 |

Niebieskie punkty to specjalne prawe P₂, zielone romby to pełne PPP. Rysunki 1–3 wycięto ze stron 9–11 polskiego PDF-u.

![Okno od 20: pięć prawych P₂ i dwa PPP](grafiki/window-20-pl.png)

![Okno od 100: dziesięć prawych P₂ i trzy PPP](grafiki/window-100-pl.png)

![Okno od 100012: pełny zakres i powiększenie początku](grafiki/window-100012-pl.png)

## English

### What’s in this repository?

| File | Contents |
|---|---|
| [`Berger_PPP_Bateman_Horn_EN.pdf`](Berger_PPP_Bateman_Horn_EN.pdf) | English paper: PPP states, special right semiprimes, CRT windows, and CL compensation under the Bateman–Horn conjecture. |
| [`Berger_PPP_Bateman_Horn_PL.pdf`](Berger_PPP_Bateman_Horn_PL.pdf) | Polish paper: PPP states, special right semiprimes, CRT windows, and CL compensation under the Bateman–Horn conjecture. |
| [`PPP_Bateman_Horn_EN.lean`](PPP_Bateman_Horn_EN.lean) | Lean 4 formalization with English comments. |
| [`PPP_Bateman_Horn_PL.lean`](PPP_Bateman_Horn_PL.lean) | Lean 4 formalization with Polish comments. |

For $m\ge1$, let $L=6m-1$, $C=12m^2-1$, $R=6m+1$, $N=3C$, and $Q=LR=N+2$. **PPP** means all three values are prime. Then $N$ and $Q$ are semiprimes and $(L,R)$ is a twin-prime pair. A **special right P₂** requires both arms to be prime, but not the centre. Prime arms with a composite centre give **PCP**, not PPP. A semiprime has exactly two prime factors counted with multiplicity.

### Section 13 — chain of implications

[Mathematical conclusions in the English PDF](Berger_PPP_Bateman_Horn_EN.pdf#page=13), following equation (13.1):

**BH for the triple ⇒ infinitely many PPP ⇔ infinitely many special P₂P₂ pairs ⇒ infinitely many special right P₂ ⇔ infinitely many twin-prime pairs.**

**Separate route:** BH for the two arms ⇒ infinitely many special right P₂ ⇒ infinitely many twin-prime pairs. This route does not require the centre to be prime.

The steps from BH to infinitude are conditional; the remaining arrows follow from the arithmetic of the construction. The pair $(3,5)$ is the only exception to the representation $(6m-1,6m+1)$ and does not affect infinitude. Prime arms alone do not imply that $C$ is prime.

### Windows, CL compensation, and Lean

The integer window is $a<m\le W(a)$, where $W(a)=\lfloor\sqrt{3a^2+a}\rfloor$. The conditional localization concerns these windows of length comparable to $a$, not arbitrary short intervals. Under the paper's analytic inputs, the PPP count $N_P(a)$ and the CRT main term $M_0(a)$ satisfy $N_P(a)/M_0(a)\to e^{3\gamma}/8$. CL gives a positive count in every sufficiently late window, not a universal empirical bound for every window.

| Lean declaration | Scope |
|---|---|
| `ppp_iff_special_p2p2`, `right_p2_iff` | Equivalences at a fixed $m\ge1$, without BH. |
| `BH_PPP_windows`, `BH_right_windows` | Localization under the relevant BH instance, with $S>0$ and `WindowScale` for the family size. |
| `CL_locates_PPP` | Localization via CL, also requiring `MertensInputs` and $0<\delta<e^{3\gamma}/8$. |

**Verification:** [English Lean](PPP_Bateman_Horn_EN.lean) and [Polish Lean](PPP_Bateman_Horn_PL.lean) were recompiled with **Lean 4.37.0-rc2**, Mathlib `0c200c9b54fe785fbaeea52be8f47c60245788bc`. Both runs exited 0 with no warnings, 27 axiom reports per run (`propext`, `Classical.choice`, `Quot.sound`), and no `sorryAx`. The analytic inputs remain explicit in the theorem signatures. The [English PDF](Berger_PPP_Bateman_Horn_EN.pdf) and [Polish PDF](Berger_PPP_Bateman_Horn_PL.pdf) contain the full text; this subset does not include separate scripts or CSVs.

### Finite examples and plots

The counts below were independently reproduced by trial division. They verify three finite windows, not the asymptotic result.

| Start $a$ | End $W(a)$ | Special right P₂ | PPP | First PPP index $m$ |
|---:|---:|---:|---:|---:|
| 20 | 34 | 5 | 2 | 25 |
| 100 | 173 | 10 | 3 | 107 |
| 100012 | 173226 | 3131 | 462 | 100067 |

Blue dots mark special right P₂; green diamonds mark PPP. Figures 1–3 were cropped from pages 9–11 of the English PDF.

![Window starting at 20: five right P₂ and two PPP](grafiki/window-20-en.png)

![Window starting at 100: ten right P₂ and three PPP](grafiki/window-100-en.png)

![Window starting at 100012: full range and zoom](grafiki/window-100012-en.png)
