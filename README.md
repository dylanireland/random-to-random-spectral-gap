# The sharp spectral gap of random-to-random shuffling on linear extensions

By Dylan Ireland, December 2026. Not peer reviewed. Corrections are welcome: please open an issue.

The paper is on Hexagon: [hexagon:2612.07343](https://hexagonmath.org/2612.07343).

In 2014 A. Ayyer, A. Schilling and N. M. Thiéry asked how fast a certain way of shuffling cards mixes when
some cards have to stay before others [1]. They conjectured an exact bound for its speed, the same for
every set of such rules. The paper in this repository, [paper.tex](paper.tex), proves the conjecture.

## The shuffle

Take n cards and some rules of the form "a has to come before b". The rules must not contradict each other.
Mathematicians call such a set of rules a partially ordered set, or poset, and an order of the cards that
obeys all rules a linear extension.

One step of the shuffle picks two positions at random, and they may be the same. The card at the first
position walks to the second one by changing places with its neighbors. If it meets a card that it must not
pass, it stops there, and the other card walks on instead.

An example with four cards and the single rule "a before b": the deck is a c b d, and the card at position 1
has to walk to position 4.

| Deck | What happens |
| --- | --- |
| a c b d | a passes c |
| c a b d | a must not pass b, so a stops and b walks on |
| c a d b | b has passed d and is at position 4 |

Without any rules this is a well known shuffle: take out a random card and put it back at a random place.

## The question and the answer

After many steps all allowed orders are about equally likely. How fast the deck gets there in the long run
depends on one number, the second largest eigenvalue of the shuffle. In the long run every step multiplies
what is left of the starting order by at most this number, so a smaller number means faster mixing.

The conjecture says: whenever the rules leave more than one order, this number is at most

    (1 + 1/n) (1 - 2/n)

and it is equal to this exactly if the cards fall into two or more groups with no rule between them. (Two
cards are in the same group if a chain of rules connects them.) For four cards the bound is 0.625.

This is true for every n and every set of rules. The paper also shows how often the number occurs as an
eigenvalue: with r groups, r - 1 times.

## The idea of the proof

Turn the cards over one at a time, from left to right. The proof goes backwards through this process: it
starts when almost everything is known and adds one unknown card in every step. Two facts about the rules
are needed. One is an inequality of Fishburn about two cards that can both be on top [6]. The other is an
identity for three cards in a row. The rest is linear algebra, and at its end there is a small expression in
two variables that has to be positive, which one can see from an explicit formula.

## Check it

    python3 verify.py

This needs Python 3.8 or later and no other packages, and it takes about ten seconds. The last line has to
be CONFIRMED. The program knows only the rules of the shuffle. It goes through every set of rules on up to 5
cards, and through 271 of the 318 on 6 cards, where sets that differ only by the names of the cards count
once. For each of them it writes down the table of all chances and tests the bound, the case of equality and
the multiplicity in whole numbers, without rounding. It also checks lemmas of the paper.

    python3 second_check.py

This takes about half a minute. It shares no code with the first program, counts the eigenvalues in another
way for up to 5 cards, and tests the steps of the proof. Both programs run on GitHub after every change.

The programs only cover small cases. That the statement holds for every number of cards rests on the proof,
which does not use them.

## Earlier work

- Ayyer, Schilling and Thiéry [1] introduced the shuffle with rules and made the conjecture. They proved it
  for rules that form separate chains, showed that the number occurs whenever there are two or more groups,
  and tested the conjecture numerically for all sets of rules on up to 7 cards.
- Without rules, and for decks in which some cards are equal, Dieker and Saliola [3] found all eigenvalues.
  That the number above is an eigenvalue of the shuffle without rules is due to Uyemura-Reyes [5].
- H. Wang [2] came closest. In November 2026 they proved for every set of rules that the gap, which is 1 minus
  the second largest eigenvalue, is at least (n+1)/n^2. The conjecture asks for (n+2)/n^2. They also stated an
  inequality that is equivalent to the missing bound. The proof here takes a different way.
- The inequality of Fishburn [6] is used in the form given by Chan and Pak [4]. The paper has a proof of it.

How the work was made is stated in the Acknowledgments of the paper.

1. A. Ayyer, A. Schilling and N. M. Thiéry, [Spectral gap for random-to-random shuffling on linear
   extensions](https://arxiv.org/abs/1412.7488), *Experimental Mathematics* 26 (2017), 22-30.
2. H. Wang, [Optimal mixing of random-to-random shuffling on linear
   extensions](https://arxiv.org/abs/2611.19829v1), preprint, version 1, 15 November 2026.
3. A. B. Dieker and F. V. Saliola, [Spectral analysis of random-to-random Markov
   chains](https://arxiv.org/abs/1509.08580), *Advances in Mathematics* 323 (2018), 427-485.
4. S. H. Chan and I. Pak, [Correlation inequalities for linear
   extensions](https://arxiv.org/abs/2211.16637), *Advances in Mathematics* 458 (2024), 109954.
5. J.-C. Uyemura-Reyes, *Random walk, semi-direct products, and card shuffling*, Ph.D. thesis, Stanford
   University, 2002.
6. P. C. Fishburn, [A correlational inequality for linear extensions of a
   poset](https://doi.org/10.1007/BF00565648), *Order* 1 (1984), 127-137.

The paper has the full list of references.

## License and citation

Programs: MIT License. Paper and text: CC BY 4.0. See [LICENSE](LICENSE) and
[LICENSE-TEXT.md](LICENSE-TEXT.md). To cite this work, use [CITATION.cff](CITATION.cff) or the "Cite this
repository" button on GitHub.
